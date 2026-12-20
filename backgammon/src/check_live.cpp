// Independent verifier for the normalized money experiment. No graph file or
// solver code. Verify all bracket inequalities, the two fixed policies'
// stake supersolution, and a positive-probability attractor against deviations.
#include "audit_turns.hpp"
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <fstream>
#include <vector>
using namespace std;
using independent::Men;
using Equity=array<int32_t,8>;
using Moment=array<int32_t,4>;
using Rank=array<uint8_t,4>;
using I=int64_t;
constexpr I S=1LL<<28;
constexpr I unit=16;
static_assert(endian::native==endian::little);
void need(bool ok,const char *why) {if(!ok) throw runtime_error(why);}

template<class T> vector<T> load(const char *path,int n) {
    vector<T> v(n);
    ifstream f(path,ios::binary);
    need(bool(f.read(reinterpret_cast<char*>(v.data()),n*sizeof(T))) && f.peek()==EOF,"file size");
    return v;
}

struct Scan : independent::Walker {
    const vector<Equity> &v;
    const vector<Moment> &h;
    const vector<Rank> &r;
    // Bits 0,1,2 report equity, stake or rank failures respectively.
    int audit(Men a, Men b,int id) const {
        I sum[8]{},stake[4]{};
        bool win[4]{};
        for(int d=1;d<=6;d++) for(int e=1;e<=d;e++) {
            Turns t=legal(a,b,d,e);
            int w=1+(e!=d);
            need(t.count>0,"no play");
            int choose[2]={t.ends[0],t.ends[0]};
            Equity low=v[t.ends[0]];
            bool force[2]={true,true};
            for(int i=0;i<t.count;i++) {
                int j=t.ends[i];
                for(int x=0;x<8;++x) low[x]=min(low[x],v[j][x]);
                for(int role=0;role<=1;++role) {
                    int col=3-2*role;
                    int c=choose[role];
                    if(pair(v[j][col],j)<pair(v[c][col],c)) choose[role]=j;
                    int rank=r[j][col];
                    if(j<3 || !rank || rank>=r[id][2*role]) force[role]=false;
                }
            }
            for(int k=0;k<8;k++) sum[k]-=I(w)*low[k<4?(3-k):(k^1)];
            for(int role=0;role<2;role++) {
                int j=choose[role];
                int col=2*role;
                win[col]|=force[role];
                int rank=r[j][2-col];
                win[col+1]|=(j<3 || (rank && rank<r[id][col+1]));
                stake[col]+=I(w)*h[j][3-col];
                stake[col+1]+=I(w)*h[j][2-col];
            }
        }
        int flags=0;
        I lowerOffer=min(S,I(2)*I(v[id][0]))*36;
        I upperOffer=min(S,I(2)*I(v[id][1]))*36;
        for(int k=0;k<8;k+=2) {
            I lower=k?max(sum[k],lowerOffer):sum[k];
            I upper=k?max(sum[k+1],upperOffer):sum[k+1];
            if(I(v[id][k])*36>lower || I(v[id][k+1])*36<upper) flags|=1;
        }
        bool offer=lowerOffer>sum[2], take=I(2)*v[id][1]<=S;
        if(offer) {
            stake[2]=take?stake[0]*2:unit*36;
            stake[3]=take?stake[1]*2:unit*36;
            win[3]=win[1];
        }
        win[2]=take && win[0] && win[2];
        for(int k=0;k<4;++k) {
            if(I(h[id][k])*36<stake[k]) flags|=2;
            bool positive=k&1?v[id][k-1]>0:v[id][k+1]<0;
            if((r[id][k] && !win[k]) || (positive && !r[id][k])) flags|=4;
        }
        return flags;
    }
};
int main(int argc,char **argv) try {
    bool single=argc==6 && string(argv[5])=="single";
    if(argc!=5 && !single) throw invalid_argument("check_live N normalized pair ranks [single]");
    int n=stoi(argv[1]);
    need(n>=1 && n<=3,"men");
    int m=n==1?26:n==2?351:3276;
    auto v=load<Equity>(argv[2],m*m);
    auto h=load<Moment>(argv[3],m*m);
    auto r=load<Rank>(argv[4],m*m);
    for(int i=0;i<3;++i) {
        for(int k=0;k<8;k++) need(v[i][k]==(!single && k<6?-(i+1)*S:-S),"scores");
        for(int k=0;k<4;k++) need(h[i][k]==unit,"terminal stake");
    }
    int width=0,peak=0,maxrank=0;
    for(int i=0;i<m*m;i++) for(int j=0;j<4;j++) {
        int l=v[i][2*j],u=v[i][2*j+1];
        need(l>= -3*S && l<=u && u<=3*S,"equity range");
        width=max(width,u-l);
        need(h[i][j]>=unit,"stake range");
        peak=max(peak,h[i][j]);
        maxrank=max(maxrank,int(r[i][j]));
    }
    auto sides=independent::sides(n);
    Scan scan{{m},v,h,r};
    int badV=0,badH=0,badR=0,live=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:badV,badH,badR,live)
    for(int a=1;a<m;a++) {
        uint32_t enemy=independent::mirror(sides[a]);
        for(int b=1;b<m;b++) if(!(sides[b].used&enemy)) {
            int flags=scan.audit(sides[a],sides[b],a*m+b);
            live++;badV+=bool(flags&1);badH+=bool(flags&2);badR+=bool(flags&4);
        }
    }
    cout<<"positions="<<live<<" maxWidth="<<width<<"/"<<S<<" stakeMax="<<peak<<"/"<<unit
        <<" rankMax="<<maxrank<<" errors="<<badV<<","<<badH<<","<<badR<<"\n";
    need(live==(n==1?601:n==2?106552:7953353)&&!badV&&!badH&&!badR,"replay");
} catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
