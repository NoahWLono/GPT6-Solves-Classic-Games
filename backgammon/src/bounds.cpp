// Disk-backed ordinary cubeless home-board equity. Integral fixed point grid.
// The data array is indexed by [opponent][roller], both in increasing pips.
#include "bear.hpp"
#include <chrono>
#include <fcntl.h>
#include <fstream>
#include <sys/mman.h>
#include <unistd.h>
#include <string>

namespace {
using namespace bg;
using Int = int32_t;
using Wide = int64_t;
constexpr Int S = (1<<30)-1;
constexpr int tile = 128;
struct Matrix {
    Int *p;
    int n, fd;
    size_t bytes;
    Matrix(const char *path,int size,bool resume):n(size),bytes(size_t(n)*n*sizeof(Int)){
        if(std::string(path)=="-"){
            if(resume)throw std::invalid_argument("in-memory mode cannot resume");
            fd=-1;
            p=static_cast<Int*>(mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0));
            if(p==MAP_FAILED)throw std::runtime_error("in-memory allocation");
            madvise(p,bytes,MADV_NOHUGEPAGE);
            return;
        }
        fd=open(path,O_RDWR|(resume?0:O_CREAT|O_EXCL),0644);
        if (fd<0) throw std::runtime_error("file open failed (already exists?)");
        if (!resume && posix_fallocate(fd,0,bytes)) throw std::runtime_error("cannot allocate");
        if (lseek(fd,0,SEEK_END)!=off_t(bytes)) throw std::runtime_error("wrong file length");
        p=static_cast<Int*>(mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0));
        if (p==MAP_FAILED) throw std::runtime_error("mmap");
    }
    Int* operator[](int i) const {return p+size_t(n)*i;}
    void sync() const {
        if (msync(p,bytes,MS_SYNC)) throw std::runtime_error("msync");
    }
    ~Matrix() {munmap(p,bytes);if(fd>=0)close(fd);}
};

// One mover row, contiguous block of adversaries. Children read from previous strata.
void block(Matrix &v, const Edges &edges, int a, int lo, int hi) {
    alignas(64) Wide sum[tile]{};
    alignas(64) Int best[tile];
    int m=hi-lo;
    for (int r=0;r<21;++r) {
        auto &list=edges[r];
        std::copy_n(v[list[0]]+lo,m,best);
        for (size_t j=1;j<list.size();++j) {
            const Int *row=v[list[j]]+lo;
            #pragma omp simd
            for (int k=0;k<m;++k) best[k]=std::min(best[k],row[k]);
        }
        const int w=weight(r);
        #pragma omp simd
        for (int k=0;k<m;++k) sum[k]+=Wide(w)*best[k];
    }
    for (int k=0;k<m;++k) {
        // Nearest, ties away from zero. |sum| <= 72*S, far below 2^63.
        v[lo+k][a]=Int((sum[k]<0 ? 18-sum[k] : -18-sum[k])/36);
    }
}

void rectangle(Matrix &v,const Graph &g,int a0,int a1,int b0,int b1) {
    #pragma omp parallel for collapse(2) schedule(dynamic,1)
    for (int b=b0;b<b1;b+=tile) for (int a=a0;a<a1;a+=32) {
        for (int i=a;i<std::min(a+32,a1);++i)
            block(v,g.next[i],i,b,std::min(b+tile,b1));
    }
}
} // namespace

int main(int argc,char **argv) try {
    if (argc<3 || argc>4) throw std::invalid_argument("bounds N output [resume]");
    bool resume=argc==4 && std::string(argv[3])=="resume";
    Graph g(std::stoi(argv[1]));
    int n=g.boards.size();
    Matrix v(argv[2],n,resume);
    std::string done=std::string(argv[2])+".done";
    int start=1;
    if (resume) {
        std::ifstream file(done);
        int check;
        if (!(file>>check>>start) || check!=n || start<1 || start>n)
            throw std::runtime_error("bad checkpoint");
    } else {
        for (int i=1;i<n;++i) v[0][i]=g.men[i]==15 ? -2*S : -S;
    }
    auto now=std::chrono::steady_clock::now;
    auto begin=now();
    // Each stratum groups one pip count. Both orientations for all smaller
    // boards must be complete before the next stratum.
    for (int l=start,h;l<n;l=h) {
        int pip=pips(g.boards[l]);
        h=l+1;
        while (h<n && pips(g.boards[h])==pip) ++h;
        // F[a,b] = -mean min F[b,c]. When a old, b new, F[b,c] has
        // new roller and old opponent, which has to be filled first.
        rectangle(v,g,l,h,1,l);
        rectangle(v,g,1,l,l,h);
        rectangle(v,g,l,h,l,h);
        if (v.fd>=0 && (pip%5==0 || h==n)) {
            v.sync();
            {
                std::ofstream file(done+".tmp");
                file<<n<<" "<<h<<"\n";
                file.close();
                if (!file) throw std::runtime_error("checkpoint write");
            }
            if (rename((done+".tmp").c_str(),done.c_str())) throw std::runtime_error("rename");
        }
        std::cerr<<"pips="<<pip<<" sideLimit="<<h<<" live="<<int64_t(h-1)*(h-1)
                 <<" elapsed="<<std::chrono::duration<double>(now()-begin).count()
                 <<" diagonal="<<v[h-1][h-1]<<"\n";
    }
    if(v.fd<0){
        for(size_t at=0;at<v.bytes;){
            size_t len=std::min(size_t(1)<<24,v.bytes-at);
            auto start=(char*)v.p+at;
            std::cout.write(start,len);
            if(!std::cout)throw std::runtime_error("pipe write");
            madvise(start,len,MADV_DONTNEED);
            at+=len;
        }
        std::cout.flush();
        if(!std::cout)throw std::runtime_error("pipe flush");
    }
    return 0;
} catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
