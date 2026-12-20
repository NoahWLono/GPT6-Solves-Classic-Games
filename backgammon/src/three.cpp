// Untrusted proposal of full 3-away or 4-away policies for one original checker.
// Emits a delta stream of decisions only. No valuation from this program
// takes part in checking the certificate.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Z=__int128;
constexpr Z unit=Z(1)<<80,tol=1<<18;
constexpr int N=601,S=2*N,layers=6;
constexpr int stake[layers]={1,2,2,4,4,8};
constexpr int start[layers]={2,2,2,2,3,5};
constexpr int next[layers][2]={{1,2},{-1,3},{4,-1},{5,-1},{-1,-1},{-1,-1}};
constexpr int width=S*23;
int board[26][26];

struct Row {
    // One coefficient-one successor per double, one coefficient-two
    // successor per unequal pair, alternatives recorded separately.
    struct Pair {int a,b,t;};
    int one[6],two[15],length=0;
    Pair alt[15];
    template<bool record> Z sum(Z* y,int p,int* bits)const{
        Z even=0,odd=0;
        for(int a:one)odd+=y[a];
        for(int a:two)even+=y[a];
        for(int k=0;k<length;k++){
            const auto [a,b,t]=alt[k];
            Z change=y[b]-y[a];
            if(p)even+=std::min(change,Z(0));
            else even+=std::max(change,Z(0));
            if constexpr(record) if((p?-change:change)>tol)*bits|=1<<t;
        }
        return odd+even*2;
    }
} graph[S];

void setup(){
    int k=0;
    for(int z=2;z<=50;z++)if(z!=25)
        for(int i=std::max(1,z-25);i<=std::min(25,z-1);i++)board[i][z-i]=k++;
    assert(k==N);
    for(int x=1;x<=25;x++)for(int y=1;y<=25;y++)if(x+y!=25)
        for(int p=0;p<=1;p++){
            Row &g=graph[2*board[x][y]+p];
            auto trace=[&](int a,int b){
                int i=x,j=y,u=0,last=0;
                while(i>0 && u<(a==b?4:2)){
                    i-=last=(u==0?a:b);
                    ++u;
                    if(i>0 && i+j==25)j=25;
                }
                int rank=u*10+(u==1?last:0);
                return std::pair{rank,i<=0?S+2*p+(j>=19):2*board[j][i]+1-p};
            };
            int t=0,v=0;
            for(int a=1;a<=6;a++)for(int b=a;b<=6;b++,t++){
                auto [c,i]=trace(a,b);
                auto [d,j]=trace(b,a);
                if(c<d)i=j;
                if(d<c)j=i;
                if(i>j)std::swap(i,j);
                if(a==b)g.one[a-1]=i;
                else{
                    g.two[v++]=i;
                    if(i!=j)g.alt[g.length++]={i,j,t};
                }
            }
        }
}

Z read(std::istream& f){
    std::string a;
    if(!(f>>a))throw std::runtime_error("basis short");
    Z s=0;
    for(char c:a){
        if(c<'0'||c>'9'||s>=(Z(1)<<120))throw std::runtime_error("bad integer");
        s=s*10+(c-'0');
    }
    return s;
}
Z power[25];
Z scaled(Z a,Z b){
    constexpr Z mask=(Z(1)<<40)-1;
    Z x=a>>40,y=b>>40,i=a&mask,j=b&mask;
    return x*y+((x*j+y*i+((i*j)>>40))>>40);
}
using Field=std::array<Z,S+4>;
struct Layer {
    Field last{},penult{},value{},ask{},acc{};
    int decisions[S]{};
    long long rounds=0,changes=0;
} data[layers];
std::vector<Z> G;
int updates=0;
long long flips=0;
Z mag(Z z){return z<0?-z:z;}
void compute(int k,int n,const std::array<Z,4>& costs,std::vector<int>& record){
    auto& r=data[k];
    auto& y=r.value;
    int c=stake[k];
    auto win=[&](int j)->Z{
        return j>=n?power[n]:scaled(G[n-j],power[j]);
    };
    auto loss=[&](int j)->Z{return j<4?costs[j]:Z(0);};
    y[S]=win(2*c);
    y[S+1]=win(3*c);
    y[S+2]=loss(2*c);
    y[S+3]=loss(3*c);
    bool legal[2];
    Z drop[2]={win(c),loss(c)};
    for(int p=0;p<2;p++){
        int z=next[k][p];
        legal[p]=z>=0&&start[z]<=n;
        if(legal[p]){
            for(int i=p;i<S;i+=2){
                // The taker is on the opposite side, so the offerer
                // must roll in the successor context.
                Z take=r.acc[i]=data[z].value[i];
                r.ask[i]=p?std::max(drop[p],take):std::min(drop[p],take);
            }
        }else{
            for(int i=p;i<S;i+=2)
                r.ask[i]=p?Z(1)<<115:-unit;
        }
    }
    for(int i=0;i<S;i++)y[i]=r.last[i]*2-r.penult[i];
    for(int it=0;;it++){
        ++r.rounds;
        Z diff=0;
        for(int i=0;i<S;i++){
            Z z=(graph[i].sum<false>(y.data(),i&1,nullptr)+18)/36;
            z=(i&1)?std::min(z,r.ask[i]):std::max(z,r.ask[i]);
            diff=std::max(diff,mag(y[i]-z));
            y[i]=z;
        }
        if(diff<=1024)break;
        if(it>160)throw std::runtime_error("candidate convergence");
    }
    r.penult=r.last;
    r.last=y;
    for(int i=0;i<S;i++){
        int p=i&1,bits=0;
        Z roll=graph[i].sum<true>(y.data(),p,&bits);
        if(legal[p]){
            Z diff=r.ask[i]*36-roll;
            if((p?-diff:diff)>36*tol)bits|=1<<21;
            Z offer=r.acc[i]-drop[p];
            if((p?offer:-offer)>=-tol)bits|=1<<22;
        }
        unsigned delta=unsigned(bits^r.decisions[i]);
        if(delta)++r.changes;
        while(delta){
            int j=__builtin_ctz(delta);
            record.push_back(k*width+i*23+j);
            delta&=delta-1;
        }
        r.decisions[i]=bits;
    }
}
Z opening(){
    int a=2*board[24][24];
    Z s=0;
    for(int i:{a,a+1}){
        const auto& g=graph[i];
        assert(!g.length);
        for(int j:g.two)s+=data[0].value[j];
    }
    return (s+15)/30;
}
}
int main(int argc,char**argv){
    bool four=argc==5&&std::string(argv[4])=="four";
    if(argc!=4&&!four){std::cerr<<"three basis stream n [four]\n";return 2;}
    std::ifstream f(argv[1]);
    std::ofstream o(argv[2]);
    o.exceptions(std::ios::failbit|std::ios::badbit);
    int limit=std::atoi(argv[3]),end;
    if(!(f>>end)||limit<2||limit>end||limit>10000000)throw std::runtime_error("range");
    setup();
    G.resize(limit+1);
    G[0]=unit;
    G[1]=read(f);
    for(auto& t:power)t=read(f);
    std::vector<int> delta;
    o<<(four?"four-v1 ":"three-v1 ")<<limit<<'\n';
    int prev=0;
    for(int n=0;n<=limit;n++){
        Z p=read(f),c=read(f);
        std::array<Z,4> costs={0,p,c,0};
        if(four)costs={0,read(f),p,c};
        if(n<2)continue;
        delta.clear();
        for(int k=layers-1;k>=0;--k)if(start[k]<=n)compute(k,n,costs,delta);
        G[n]=opening();
        if(!delta.empty()){
            o<<n;
            for(int j:delta)o<<" "<<j;
            o<<'\n';
            ++updates;
            flips+=delta.size();
            prev=n;
        }
        if(n%5000==0||n==limit||n==10||n==100||n==1000){
            std::cout<<"score="<<n<<" scaled="<<double(G[n])/double(unit)
                <<" updates="<<updates<<" flips="<<flips<<" last="<<prev
                <<" cpu="<<double(std::clock())/CLOCKS_PER_SEC<<"\n"<<std::flush;
            o.flush();
        }
    }
    for(int k=0;k<layers;k++)
        std::cout<<"layer="<<k<<" rounds="<<data[k].rounds<<" changed_rows="<<data[k].changes<<"\n";
    o<<"end\n";
    o.close();
}
