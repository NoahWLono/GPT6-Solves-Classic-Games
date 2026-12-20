// Independent single-pass verifier for a common weighted sup norm.
// Requires the interval reached by cutoff.cpp, not just a local barrier.
#include "audit_turns.hpp"
#include <iostream>
#include <fstream>
#include <stdexcept>
using namespace independent;
using namespace std;
using I=int64_t;
using Box=array<int32_t,8>;
using H=array<uint16_t,2>;
constexpr I S=1<<28;
void require(bool b,const char *why){if(!b)throw runtime_error(why);}
template<class T>vector<T> read_file(const char *path,int n){
    vector<T> a(n);
    ifstream input(path,ios::binary);
    require(bool(input.read((char*)a.data(),n*sizeof(T)))&&input.peek()==EOF,"size");
    return a;
}

int main(int argc,char **argv) try {
    static_assert(endian::native==endian::little && sizeof(H)==4);
    if(argc<4||argc>5)throw invalid_argument("check_weights N verified_table weights [margin]");
    I gap=argc==5?stoll(argv[4]):0;
    require(0<=gap && gap<=S,"margin");
    auto all=sides(stoi(argv[1]));
    int m=int(all.size());
    Walker w{m};
    auto b=read_file<Box>(argv[2],m*m);
    auto h=read_file<H>(argv[3],m*m);
    for(int i=0;i<m*m;++i) for(int r:{0,2})
        require(b[i][r]>=-3*S && b[i][r]<=b[i][r+1] && b[i][r+1]<=3*S,"box");
    for(int i=0;i<3;i++)require(!h[i][0] && !h[i][1],"terminal");
    int count=0,flag=0,peak=0,slack=INT32_MAX;
    I branches=0,offers=0,takes=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:count,branches,offers,takes) reduction(max:flag,peak) reduction(min:slack)
    for(int a=1;a<m;++a) {
        uint32_t invalid=mirror(all[a]);
        for(int z=1;z<m;++z)if(!(invalid&all[z].used)) {
            Men self=all[a],other=all[z];
            int id=a*m+z;
            I lower[2]{},upper[2]{};
            int moment[2]{};
            for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
                auto t=w.legal(self,other,d,e);
                int weight=1+(d!=e);
                for(int i=0;i<2;++i){
                    int k=2-2*i;
                    I l=-4*S,u=-4*S;
                    for(int j=0;j<t.count;j++){
                        int x=t.ends[j];
                        l=max(l,-I(b[x][k+1]));
                        u=max(u,-I(b[x][k]));
                    }
                    int worst=-1;
                    for(int j=0;j<t.count;j++){
                        int x=t.ends[j];
                        if(-I(b[x][k])+gap>=l) worst=max(worst,int(h[x][1-i]));
                    }
                    if(worst<0) flag=1;
                    moment[i]+=weight*worst;
                    lower[i]+=weight*l;upper[i]+=weight*u;
                }
            }
            // Both extrema are in 36*S units. Strict elimination only.
            bool optionalRoll=upper[1]+36*gap>=min<I>(36*S,2*lower[0]);
            bool optionalOffer=min<I>(36*S,2*upper[0])+36*gap>=lower[1];
            bool optionalTake=optionalOffer && 2*lower[0]<=36*(S+gap);
            offers+=optionalOffer;takes+=optionalTake;
            int dd=optionalTake?2*moment[0]:0;
            int rr=optionalRoll?moment[1]:0;
            slack=min({slack,36*int(h[id][0])-moment[0],36*int(h[id][1])-max(dd,rr)});
            peak=max({peak,int(h[id][0]),int(h[id][1])});
            branches+=1+int(optionalRoll)+int(optionalTake);
            count++;
        }
    }
    cout<<"margin="<<gap<<" positions="<<count<<" retainedBranches="<<branches<<" offers="<<offers
        <<" takes="<<takes<<" minSlack="<<slack<<"/36 maxWeight="<<peak<<" errors="<<flag<<endl;
    require(count>0 && peak>0 && slack>=36 && !flag,"no contraction");
} catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
