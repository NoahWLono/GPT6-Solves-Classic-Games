// Unlimited normalized cube at home. Stage one solves both owned rights.
// Only upper endpoints must be archived. The witness for a lower endpoint
// is the outward-rounded Bellman expression on these same upper endpoints.
#include "bear.hpp"
#include <chrono>
#include <cstdio>
#include <fstream>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>
#include <filesystem>
#include <zstd.h>
namespace {
using namespace bg;
constexpr int S=16383;
constexpr int B=128;
using Pair=std::array<int16_t,2>;
using Gap=std::array<uint8_t,2>;
static_assert(sizeof(Pair)==4 && sizeof(Gap)==2 && std::endian::native==std::endian::little);
int down(int x){return (x-(x<0?35:0))/36;}
int offer(int v){return std::min(S,2*v);}
void need(bool ok,const char *msg){if(!ok)throw std::runtime_error(msg);}
struct Table {
    int n,fd;
    size_t count;
    std::string path;
    Pair *u;
    std::vector<Gap> gap;
    Table(int size,std::string file,bool resume):
           n(size),count(size_t(n)*n),path(std::move(file)),gap(count) {
        fd=open(path.c_str(),O_RDWR|(resume?0:O_CREAT|O_EXCL),0644);
        need(fd>=0,"open output (already exists?)");
        const size_t bytes=count*sizeof(Pair);
        need(resume || !posix_fallocate(fd,0,bytes),"allocate");
        need(lseek(fd,0,SEEK_END)==off_t(bytes),"length");
        u=(Pair*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
        need(u!=MAP_FAILED,"mmap");
    }
    ~Table(){munmap(u,count*sizeof(Pair));close(fd);}
    size_t at(int a,int b)const{return size_t(b)*n+a;}
    int width(size_t entries)const{
        int high=0;
        for(size_t i=0;i<entries;i++) high=std::max<int>(high,std::max(gap[i][0],gap[i][1]));
        return high;
    }
    // A checkpoint only needs the leading square of the error table.
    // Interruption while extending U cannot modify the completed square.
    void checkpoint(int h) {
        need(!msync(u,count*sizeof(Pair),MS_SYNC),"sync");
        std::ofstream f(path+".save.tmp",std::ios::binary);
        f.write((char*)&n,4); f.write((char*)&h,4);
        std::vector<char> buffer(ZSTD_compressBound(2*n*64));
        for(int b=0;b<h;b+=64) {
            size_t off=size_t(b)*n,z=size_t(std::min(64,h-b))*n;
            size_t bytes=ZSTD_compress(buffer.data(),buffer.size(),gap.data()+off,2*z,1);
            need(!ZSTD_isError(bytes),"compress");
            f.write((char*)&bytes,sizeof(bytes));
            f.write(buffer.data(),bytes);
        }
        f.close();
        need(bool(f) && !rename((path+".save.tmp").c_str(),(path+".save").c_str()),"checkpoint");
    }
    int load(){
        std::ifstream f(path+".save",std::ios::binary);
        int k=0,h=0;
        f.read((char*)&k,4); f.read((char*)&h,4);
        need(bool(f) && k==n && h>0 && h<=n,"checkpoint header");
        std::vector<char> buffer(ZSTD_compressBound(2*n*64));
        for(int b=0;b<h;b+=64) {
            size_t bytes=0;
            f.read((char*)&bytes,sizeof(bytes));
            need(bytes<=buffer.size(),"chunk");
            f.read(buffer.data(),bytes);
            size_t off=size_t(b)*n,z=size_t(std::min(64,h-b))*n;
            need(bool(f) && ZSTD_decompress(gap.data()+off,2*z,buffer.data(),bytes)==2*z,"decompress");
        }
        need(f.peek()==EOF,"end");
        return h;
    }
};

int block(Table& v,const Edges& g,int a,int lo,int hi) {
    // Paired records allow vectorizing both rights in the same load.
    alignas(64) int32_t upper[2*B]{}, lower[2*B]{};
    alignas(64) int16_t umax[2*B],lmax[2*B];
    const int len=2*(hi-lo);
    for(int i=0;i<21;++i) {
        std::fill_n(umax,len,INT16_MAX); std::fill_n(lmax,len,INT16_MAX);
        for(Id c:g[i]) {
            size_t id=v.at(lo,c);
            auto u=v.u+id;
            auto d=v.gap.data()+id;
            #pragma omp simd
            for(int k=0;k<hi-lo;++k) {
                for(int r=0;r<2;++r) {
                    int j=2*k+r;
                    umax[j]=std::min(umax[j],u[k][r]);
                    lmax[j]=std::min(lmax[j],int16_t(u[k][r]-d[k][r]));
                }
            }
        }
        int wt=weight(i);
        #pragma omp simd
        for(int j=0;j<len;++j) {
            upper[j]-=wt*lmax[j];lower[j]-=wt*umax[j];
        }
    }
    int gap=0;
    for(int k=0;k<hi-lo;++k) {
        int u0=-down(-upper[2*k+1]),l0=down(lower[2*k+1]);
        int u1=std::max(-down(-upper[2*k]),offer(u0));
        int l1=std::max(down(lower[2*k]),offer(l0));
        int width=std::max(u0-l0,u1-l1);
        if(width>255 || l0>u0 || l1>u1 || l0< -2*S || u0>2*S || l1< -2*S || u1>2*S)
            return 99999;
        gap=std::max(width,gap);
        size_t dest=v.at(a,lo+k);
        v.u[dest]={int16_t(u0),int16_t(u1)};
        v.gap[dest]={uint8_t(u0-l0),uint8_t(u1-l1)};
    }
    return gap;
}
int rect(Table &v,const Graph &g,int a0,int a1,int b0,int b1) {
    int width=0;
    #pragma omp parallel for collapse(2) schedule(dynamic,1) reduction(max:width)
    for(int b=b0;b<b1;b+=B) for(int a=a0;a<a1;a+=32)
        for(int i=a;i<std::min(a+32,a1);i++)
            width=std::max(width,block(v,g.next[i],i,b,std::min(b+B,b1)));
    need(width<=255,"gap field overflow or bad interval");
    return width;
}
}
int main(int argc,char **argv) try {
    if(argc<3 || argc>4) throw std::invalid_argument("homecube N file [resume]");
    bool resume=argc==4 && std::string(argv[3])=="resume";
    need(argc==3+int(resume),"option");
    Graph g(std::stoi(argv[1]));
    int n=g.boards.size();
    Table v(n,argv[2],resume);
    int start=1;
    if(resume)start=v.load();
    else {
        for(int i=1;i<n;i++) {
            int16_t terminal=(g.men[i]==15?-2:-1)*S;
            v.u[i]={terminal,terminal};
        }
    }
    int peak=resume?v.width(size_t(start)*n):0;
    auto begin=std::chrono::steady_clock::now();
    for(int l=start,h;l<n;l=h) {
        int p=pips(g.boards[l]);
        h=l+1;
        while(h<n && pips(g.boards[h])==p) ++h;
        peak=std::max(peak,rect(v,g,l,h,1,l));
        peak=std::max(peak,rect(v,g,1,l,l,h));
        peak=std::max(peak,rect(v,g,l,h,l,h));
        if(h==n || (p%12==0 && p<=72))v.checkpoint(h);
        std::cerr<<"pips="<<p<<" sideLimit="<<h<<" peak="<<peak<<"/"<<S<<" elapsed="
          <<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<'\n';
    }
    std::cout<<"pairs="<<int64_t(n-1)*(n-1)<<" width="<<peak<<"/"<<S<<'\n';
    return 0;
} catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
