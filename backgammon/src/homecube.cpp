// Unlimited normalized cube at home. Stage one solves both owned rights.
// Stage two uses that boundary in ordinary or Jacoby centered play.
// Only upper endpoints must be archived. The witness for a lower endpoint
// is the outward-rounded Bellman expression on these same upper endpoints.
#include "bear.hpp"
#include <chrono>
#include <cstdio>
#include <fstream>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>

namespace {
using namespace bg;
constexpr int S=16383;
constexpr int B=128;
using Pair=std::array<int16_t,2>;

static_assert(sizeof(Pair)==4 && std::endian::native==std::endian::little);
int down(int x){return (x-(x<0?35:0))/36;}
int offer(int v){return std::min(S,2*v);}
void need(bool ok,const char *msg){if(!ok)throw std::runtime_error(msg);}
template<int F> struct Table {
    using Upper=std::array<int16_t,F>;
    using Gap=std::array<uint8_t,F>;
    static_assert(sizeof(Upper)==2*F && sizeof(Gap)==F && (F==1||F==2));
    int mode;
    const Pair *owned=nullptr;
    int n,fd;
    size_t count;
    std::string path;
    Upper *u;
    std::vector<Gap> gap;
    Table(int size,std::string file,bool resume,int kind,const char *base):
           mode(kind),n(size),count(size_t(n)*n),path(std::move(file)),gap(count) {
        fd=open(path.c_str(),O_RDWR|(resume?0:O_CREAT|O_EXCL),0644);
        need(fd>=0,"open output (already exists?)");
        const size_t bytes=count*sizeof(Upper);
        need(resume || !posix_fallocate(fd,0,bytes),"allocate");
        need(lseek(fd,0,SEEK_END)==off_t(bytes),"length");
        u=(Upper*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
        need(u!=MAP_FAILED,"mmap");
        if constexpr(F==1) {
            int data=open(base,O_RDONLY);
            need(data>=0 && lseek(data,0,SEEK_END)==off_t(count*sizeof(Pair)),"owned table");
            owned=(const Pair*)mmap(nullptr,count*sizeof(Pair),PROT_READ,MAP_SHARED,data,0);
            close(data);
            need(owned!=MAP_FAILED,"ownership mapping");
        }
    }
    ~Table(){
        munmap(u,count*sizeof(Upper));close(fd);
        if(owned)munmap(const_cast<Pair*>(owned),count*sizeof(Pair));
    }
    size_t at(int a,int b)const{return size_t(b)*n+a;}
    int width(size_t entries)const{
        int high=0;
        for(size_t i=0;i<entries;i++) for(int k=0;k<F;++k) high=std::max<int>(high,gap[i][k]);
        return high;
    }
    void checkpoint(int h) {
        need(!msync(u,count*sizeof(Upper),MS_SYNC),"sync");
        std::ofstream f(path+".done.tmp");
        f<<n<<" "<<h<<" "<<mode<<"\n";
        f.close();
        need(bool(f) && !rename((path+".done.tmp").c_str(),(path+".done").c_str()),"checkpoint");
    }
    int load() {
        std::ifstream f(path+".done");
        int k=0,h=0;
        need(bool(f>>k>>h) && k==n && h>0 && h<=n,"checkpoint header");
        int kind=0;
        if(!(f>>kind)) need(mode==0,"missing mode");
        need(kind==mode,"checkpoint mode");
        return h;
    }
};

template<bool resume> int block(Table<2>& v,const Edges& g,int a,int lo,int hi) {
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
                    if constexpr(!resume)lmax[j]=std::min(lmax[j],int16_t(u[k][r]-d[k][r]));
                }
            }
        }
        int wt=weight(i);
        #pragma omp simd
        for(int j=0;j<len;++j) {
            if constexpr(!resume)upper[j]-=wt*lmax[j];
            lower[j]-=wt*umax[j];
        }
    }
    int gap=0;
    for(int k=0;k<hi-lo;++k) {
        size_t dest=v.at(a,lo+k);
        int u0=resume?v.u[dest][0]:-down(-upper[2*k+1]),l0=down(lower[2*k+1]);
        int u1=resume?v.u[dest][1]:std::max(-down(-upper[2*k]),offer(u0));
        int l1=std::max(down(lower[2*k]),offer(l0));
        int width=std::max(u0-l0,u1-l1);
        if(width>255 || l0>u0 || l1>u1 || l0< -2*S || u0>2*S || l1< -2*S || u1>2*S)
            return 99999;
        gap=std::max(width,gap);
        if constexpr(!resume)v.u[dest]={int16_t(u0),int16_t(u1)};
        v.gap[dest]={uint8_t(u0-l0),uint8_t(u1-l1)};
    }
    return gap;
}
template<bool resume> int block(Table<1>& v,const Edges &g,int a,int lo,int hi) {
    alignas(64) int32_t high[B]{},low[B]{},taken[B]{};
    alignas(64) int16_t up[B],downward[B],owner[B];
    int m=hi-lo;
    for(int i=0;i<21;++i) {
        std::fill_n(up,m,INT16_MAX);std::fill_n(downward,m,INT16_MAX);
        std::fill_n(owner,m,INT16_MAX);
        for(Id c:g[i]) {
            size_t id=v.at(lo,c);
            auto u=v.u+id;
            auto d=v.gap.data()+id;
            auto p=v.owned+id;
            #pragma omp simd
            for(int k=0;k<m;++k) {
                up[k]=std::min(up[k],u[k][0]);
                owner[k]=std::min(owner[k],p[k][1]);
                if constexpr(!resume)
                    downward[k]=std::min(downward[k],int16_t(u[k][0]-d[k][0]));
            }
        }
        int wt=weight(i);
        #pragma omp simd
        for(int k=0;k<m;++k) {
            low[k]-=wt*up[k];
            taken[k]-=wt*owner[k];
            if constexpr(!resume)high[k]-=wt*downward[k];
        }
    }
    int gap=0;
    for(int k=0;k<m;++k) {
        size_t dest=v.at(a,lo+k);
        int l=std::max(down(low[k]),offer(down(taken[k])));
        int u=resume?v.u[dest][0]:std::max(-down(-high[k]),offer(v.owned[dest][0]));
        if(u-l>255 || l>u || l< -2*S || u>2*S)return 99999;
        if constexpr(!resume)v.u[dest][0]=int16_t(u);
        v.gap[dest][0]=uint8_t(u-l);
        gap=std::max(gap,u-l);
    }
    return gap;
}

template<bool resume=false,int F> int rect(Table<F> &v,const Graph &g,int a0,int a1,int b0,int b1) {
    int width=0;
    #pragma omp parallel for collapse(2) schedule(dynamic,1) reduction(max:width)
    for(int b=b0;b<b1;b+=B) for(int a=a0;a<a1;a+=32)
        for(int i=a;i<std::min(a+32,a1);i++)
            width=std::max(width,block<resume>(v,g.next[i],i,b,std::min(b+B,b1)));
    need(width<=255,"gap field overflow or bad interval");
    return width;
}
template<int F> void solve(const Graph &g,Table<F> &v,bool resume) {
    int n=v.n;
    int start=1;
    if(resume) {
        start=v.load();
        rect<true>(v,g,1,start,1,start);
    }
    else {
        for(int i=1;i<n;i++) {
            int16_t terminal=(g.men[i]==15 && v.mode!=2?-2:-1)*S;
            v.u[i].fill(terminal);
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
}
}
int main(int argc,char **argv) try {
    if(argc<3 || argc>6)throw std::invalid_argument("homecube N file [center|jacoby ownedFile] [resume]");
    bool resume=std::string(argv[argc-1])=="resume";
    int args=argc-int(resume);
    need(args==3 || args==5,"unexpected options");
    Graph g(std::stoi(argv[1]));
    int n=g.boards.size();
    if(args==3) {
        Table<2> t(n,argv[2],resume,0,nullptr);
        solve(g,t,resume);
    } else {
        std::string variant=argv[3];
        need(variant=="center"||variant=="jacoby","variant");
        Table<1> t(n,argv[2],resume,variant=="center"?1:2,argv[4]);
        solve(g,t,resume);
    }
    return 0;
} catch(const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
