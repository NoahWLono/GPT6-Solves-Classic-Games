// Standalone verifier for ownership certificates. The input is U alone.
// First scan regenerates L from U. Second scan tests U against all legal
// moves on L and all available redoubles on U. Graph comes from verify.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fcntl.h>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>
using namespace std;
constexpr int S=16383,TILE=384;
struct Item {int16_t theirs,ours;};
struct Slack {uint8_t theirs,ours;};
static_assert(sizeof(Item)==4 && sizeof(Slack)==2 && endian::native==endian::little);
void demand(bool p){if(!p)throw runtime_error("invalid input");}
template<class T> T get(ifstream& f) {
    T t;
    demand(bool(f.read(reinterpret_cast<char*>(&t),sizeof(T))));
    return t;
}
struct Row {
    array<vector<int>,21> options;
    array<int,21> weight;
};
struct Verify {
    int n;
    const Item *db;
    vector<Slack> width;
    vector<Row> moves;
    vector<int> men;
    Verify(const char *game,const char *file) {
        ifstream f(game,ios::binary);
        demand(get<uint32_t>(f)==0x78695344);
        n=get<uint32_t>(f);
        demand(n>=7 && n<=54264);
        for(int i=0;i<n;++i)men.push_back(get<uint8_t>(f));
        demand(!men[0]);
        moves.resize(n);
        for(int i=1;i<n;++i) {
            int j=0;
            demand(men[i]>0&&men[i]<=15);
            for(int a=1;a<=6;++a) for(int b=a;b<=6;++b) {
                int k=get<uint16_t>(f);
                demand(k>0);
                while(k--) {
                    int dest=get<uint16_t>(f);
                    demand(dest<i);
                    moves[i].options[j].push_back(dest);
                }
                moves[i].weight[j++]=1+(a!=b);
            }
        }
        demand(f.peek()==EOF);
        size_t size=size_t(n)*n;
        int fd=open(file,O_RDONLY);
        demand(fd>=0 && lseek(fd,0,SEEK_END)==off_t(size*4));
        db=(const Item*)mmap(nullptr,size*4,PROT_READ,MAP_SHARED,fd,0);
        close(fd);
        demand(db!=MAP_FAILED);
        width.resize(size);
        for(int i=0;i<n;++i) {
            int value=!i?0:men[i]==15?-2*S:-S;
            demand(db[i].theirs==value && db[i].ours==value);
            demand(db[size_t(i)*n].theirs==0 && db[size_t(i)*n].ours==0);
        }
    }
    ~Verify(){munmap(const_cast<Item*>(db),size_t(n)*n*4);}
    template<bool second> void pass() {
        int bad=0,wide=0;
        int64_t seen=0,errors=0;
        #pragma omp parallel for reduction(max:wide,bad) reduction(+:seen,errors) schedule(dynamic)
        for(int first=1;first<n;first+=TILE) {
            int len=min(TILE,n-first);
            for(int a=1;a<n;++a) {
                alignas(64) int theirs[TILE]{},ours[TILE]{};
                alignas(64) int16_t min0[TILE],min1[TILE];
                for(int j=0;j<21;++j) {
                    fill_n(min0,len,INT16_MAX);
                    fill_n(min1,len,INT16_MAX);
                    for(int c:moves[a].options[j]) {
                        size_t pos=size_t(c)*n+first;
                        auto known=db+pos;
                        auto diff=width.data()+pos;
                        #pragma omp simd
                        for(int i=0;i<len;++i) {
                            int16_t x=known[i].theirs, y=known[i].ours;
                            if constexpr(second) {
                                x-=diff[i].theirs;
                                y-=diff[i].ours;
                            }
                            min0[i]=min(min0[i],x); min1[i]=min(min1[i],y);
                        }
                    }
                    int wt=moves[a].weight[j];
                    #pragma omp simd
                    for(int i=0;i<len;i++) {
                        theirs[i]-=wt*min1[i];
                        ours[i]-=wt*min0[i];
                    }
                }
                for(int i=0;i<len;++i) {
                    size_t key=size_t(first+i)*n+a;
                    int x=db[key].theirs, y=db[key].ours;
                    ++seen;
                    if constexpr(second) {
                        errors+=(36*x<theirs[i] || 36*y<ours[i] || y<min(S,2*x));
                    } else {
                        // Nonnegative translation for floor division.
                        int l=(theirs[i]+36*65536)/36-65536;
                        int m=max((ours[i]+36*65536)/36-65536,min(S,2*l));
                        int d0=x-l,d1=y-m;
                        bad|=int(l< -2*S || m< -2*S || x>2*S || y>2*S ||
                                 d0<0 || d1<0 || d0>255 || d1>255);
                        wide=max(wide,max(d0,d1));
                        width[key]={uint8_t(d0),uint8_t(d1)};
                    }
                }
            }
        }
        cout<<"pass="<<(second?2:1)<<" pairs="<<seen<<" errors="<<errors
            <<" invalid_width="<<bad;
        if constexpr(!second)cout<<" maxWidth="<<wide<<"/"<<S;
        cout<<endl;
        demand(!bad && !errors && seen==int64_t(n-1)*(n-1));
    }
};
int main(int argc,char **argv) try {
    if(argc!=3)throw invalid_argument("check_homecube graph raw");
    Verify checker(argv[1],argv[2]);
    checker.pass<false>();
    checker.pass<true>();
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
