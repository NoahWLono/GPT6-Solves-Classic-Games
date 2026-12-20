// Standalone residual verifier. Reads only Python's graph and a raw integer
// matrix. Does not link the solver, use its board ranking or depend on layer order.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <unistd.h>

using namespace std;
static_assert(endian::native == endian::little);
constexpr int64_t unit = 1073741823;
constexpr int batch = 512;
struct Options {
    int freq;
    vector<uint16_t> dest;
};

template<class T> T readOne(ifstream &in) {
    T x;
    if (!in.read(reinterpret_cast<char*>(&x),sizeof(x))) throw runtime_error("truncated graph");
    return x;
}
void ensure(bool ok,const char *msg) {if (!ok) throw runtime_error(msg);}

int main(int argc,char **argv) try {
    ensure(argc==3,"check_bounds graph matrix");
    ifstream in(argv[1],ios::binary);
    ensure(readOne<uint32_t>(in)==0x78695344,"graph header");
    int n=readOne<uint32_t>(in);
    ensure(n>1 && n<=54264,"graph size");
    vector<int> left(n), height(n);
    for (int &count:left) count=readOne<uint8_t>(in);
    vector<vector<Options>> action(n);
    for(int a=1;a<n;a++) {
        ensure(left[a]>0 && left[a]<=15,"checker count");
        for(int d=1;d<=6;d++) for(int e=d;e<=6;e++) {
            int m=readOne<uint16_t>(in);
            ensure(m>0,"empty choice set");
            Options o{1+(e>d),{}};
            while(m--) {
                int j=readOne<uint16_t>(in);
                ensure(j<a,"non-decreasing edge");
                height[a]=max(height[a],height[j]+1);
                o.dest.push_back(j);
            }
            action[a].push_back(move(o));
        }
    }
    ensure(in.peek()==EOF,"trailing data");
    int fd=open(argv[2],O_RDONLY);
    size_t bytes=sizeof(int32_t)*size_t(n)*n;
    ensure(fd>=0 && lseek(fd,0,SEEK_END)==off_t(bytes),"matrix length");
    auto values=static_cast<const int32_t*>(mmap(nullptr,bytes,PROT_READ,MAP_SHARED,fd,0));
    ensure(values!=MAP_FAILED,"mapping");
    for (int i=1;i<n;i++) {
        ensure(values[i]==(left[i]==15?-2:-1)*unit,"terminal reward");
        ensure(values[size_t(i)*n]==0,"padding");
    }
    ensure(values[0]==0,"origin");
    int64_t total=0,violations=0,worst=0;
    // Split across contiguous opponent intervals and scan the entire DAG
    // independently for each. All 32-bit inputs fit 64-bit residual arithmetic.
    #pragma omp parallel for schedule(dynamic) reduction(+:total,violations) reduction(max:worst)
    for(int l=1;l<n;l+=batch) {
        int k=min(batch,n-l);
        for(int a=1;a<n;++a) {
            alignas(64) int64_t diff[batch];
            alignas(64) int32_t smallest[batch];
            for(int i=0;i<k;i++) diff[i]=36LL*values[size_t(l+i)*n+a];
            for(const Options &o:action[a]) {
                fill_n(smallest,k,INT32_MAX);
                for(uint16_t c:o.dest) {
                    const int32_t *p=values+size_t(c)*n+l;
                    #pragma omp simd
                    for(int i=0;i<k;i++) smallest[i]=min(smallest[i],p[i]);
                }
                #pragma omp simd
                for(int i=0;i<k;i++) diff[i]+=int64_t(o.freq)*smallest[i];
            }
            for(int i=0;i<k;i++) {
                int64_t resid=abs(diff[i]);
                worst=max(worst,resid);
                violations+=resid>18;
            }
            total+=k;
        }
    }
    cout<<"live="<<total<<" height="<<*max_element(height.begin(),height.end())
        <<" max_abs_residual="<<worst<<" errors="<<violations<<'\n';
    munmap(const_cast<int32_t*>(values),bytes);
    close(fd);
    ensure(total==int64_t(n-1)*(n-1) && violations==0,"Bellman failure");
    return 0;
} catch(const exception &e) {cerr<<e.what()<<'\n'; return 1;}
