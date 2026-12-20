// Independent ray comparison. The certificate is a pair of outer prices
// for each owned right. Reconstruct all choices via the count-vector rules.
#include "audit_turns.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <array>
using namespace independent;
using namespace std;
namespace {
using I=int64_t;
using W=__int128_t;
using Price=array<int32_t,8>;
using Plain=array<I,2>;
using Short=array<int32_t,4>;
using Extra=array<I,4>;
constexpr I S=I(1)<<28, E=S*S;
constexpr uint32_t maskID=(1u<<24)-1;
void ensure(bool x,const char* why){if(!x)throw runtime_error(why);}
template<class T>
vector<T> readTable(string path,int n){
    ifstream f(path,ios::binary);
    vector<T> v(n);
    ensure(f.read((char*)v.data(),size_t(n)*sizeof(T))&&f.peek()==EOF,"table length");
    return v;
}
struct Piece{
    vector<uint32_t> nodes,arcs;
    void build(const vector<Men>& side,int a){
        const int m=side.size();
        Walker check{m};
        auto taken=mirror(side[a]);
        for(int b=1;b<m;b++)if(!(side[b].used&taken)){
            nodes.push_back(a*m+b);
            auto x=side[a],y=side[b];
            for(int d=6;d>0;d--)for(int e=1;e<=d;e++){
                auto t=check.legal(x,y,d,e);
                sort(t.ends,t.ends+t.count);
                auto lim=unique(t.ends,t.ends+t.count);
                uint32_t first=t.ends[0];
                arcs.push_back(first|(uint32_t(lim-t.ends)<<24)|(uint32_t(d!=e)<<31));
                arcs.insert(arcs.end(),t.ends+1,lim);
            }
        }
        arcs.shrink_to_fit();
    }
    // Optional preliminary enclosures, intersected with the previous ones.
    void advance(const vector<Short>& in,vector<Short>& out)const{
        auto p=arcs.data();
        for(auto id:nodes){
            I s[4]{};
            for(int roll=0;roll<21;roll++){
                auto tag=*p;
                auto end=p+((tag>>24)&127);
                Short v=in[tag&maskID];
                while(++p<end)for(int k=0;k<4;k++)v[k]=min(v[k],in[*p][k]);
                for(int k=0;k<4;k++)s[k]-=I(1+(tag>>31))*v[3-k];
            }
            constexpr I bias=3*S;
            for(int k=0;k<4;k++){
                I q=(s[k]+36*bias+35*(k%2))/36-bias;
                if(k>=2)q=max(q,min(S,2*I(out[id][k-2])));
                out[id][k]=k%2?min(q,I(in[id][k])):max(q,I(in[id][k]));
            }
            ensure(out[id][0]<=out[id][1]&&out[id][2]<=out[id][3],"preliminary box");
        }
    }
};
struct Totals{
    I count=0,arcs=0,passBreaks=0,offers=0,widest=0;
    void include(const Totals& b){
        count+=b.count;arcs+=b.arcs;passBreaks+=b.passBreaks;
        offers+=b.offers;widest=max(widest,b.widest);
    }
};
struct Verify{
    const vector<Price>& x;
    const vector<Extra>& p;
    const vector<Plain>& e;
    const vector<Short>& enclosure;
    Totals scan(const Piece& piece)const{
        Totals total;
        auto u=piece.arcs.data();
        for(uint32_t id:piece.nodes){
            total.count++;
            auto a=x[id];auto b=p[id];
            for(int k=0;k<8;k+=2){
                total.widest=max(total.widest,I(a[k+1])-a[k]);
                if(k>=4)continue;
                ensure(b[k]<a[k]&&a[k+1]<b[k+1],"direction");
                ensure(b[k]<=enclosure[id][k]&&enclosure[id][k+1]<=b[k+1],"outer bound");
            }
            I r[8]{},s[4]{},plain[2]{};
            for(int roll=0;roll<21;roll++){
                auto word=*u;
                auto end=u+((word>>24)&127);
                I weight=1+(word>>31);
                // Pick at the inner box. Keep the same maximizing action
                // for lower bounds along the whole line segment.
                Price minX=x[word&maskID];Extra minP=p[word&maskID];
                Plain minE{};
                if(!e.empty())minE=e[word&maskID];
                for(++u;u<end;++u){
                    auto j=*u;
                    for(int k=0;k<4;k++){
                        if(k%2){
                            if(x[j][k]<minX[k])minP[k]=p[j][k];
                        }else minP[k]=min(minP[k],p[j][k]);
                    }
                    for(int k=0;k<8;k++)minX[k]=min(minX[k],x[j][k]);
                    if(!e.empty())for(int k=0;k<2;k++)minE[k]=min(minE[k],e[j][k]);
                }
                for(int k=0;k<8;k++)r[k]-=weight*minX[k<4?3-k:k^1];
                for(int k=0;k<4;k++)s[k]-=weight*minP[3-k];
                for(int k=0;k<2;k++)plain[k]-=weight*minE[1-k];
            }
            if(!e.empty())ensure(36*e[id][0]<=plain[0]&&plain[1]<=36*e[id][1],"plain barrier");
            I low=36*min<I>(S,2LL*a[0]),high=36*min<I>(S,2LL*a[1]);
            for(int k=0;k<8;k+=2){
                ensure(36LL*a[k]<=(k?max(r[k],low):r[k]),"inner lower");
                ensure(36LL*a[k+1]>=(k?max(r[k+1],high):r[k+1]),"inner upper");
            }
            ensure(36*b[0]<s[0]&&s[1]<36*b[1],"outer roll A");
            ensure(36*b[3]>s[3],"outer roll B");
            if(low>r[2]){
                total.offers++;
                ensure(36*b[2]<min(36*S,2*s[0]),"outer offer lower");
            }else ensure(36*b[2]<s[2],"outer roll lower");
            if(a[3]<S){
                ensure(2LL*a[1]<=a[3],"inner offer upper");
                if(2*s[1]<=36*S)ensure(2*s[1]<36*b[3],"outer offer upper");
                else{
                    total.passBreaks++;
                    // At the unique parameter where twice the interpolated
                    // A upper roll hits the old stake, B must already exceed it.
                    W lhs=W(36)*(S-2LL*a[1])*(b[3]-a[3]);
                    W rhs=W(S-a[3])*(2*s[1]-72LL*a[1]);
                    ensure(lhs>rhs,"pass breakpoint");
                }
            }
        }
        total.arcs=piece.arcs.size();
        return total;
    }
};
}
int main(int argc,char** argv)try{
    static_assert(endian::native==endian::little);
    ensure(argc==6||argc==7,"check_corridor N cube.raw plain.raw|- preliminary witness [late]");
    int n=stoi(argv[1]),k=stoi(argv[4]);
    auto all=sides(n);
    const int m=all.size(),count=m*m;
    bool single=argc==7&&string(argv[6])=="late";
    ensure((argc==6||single)&&0<=k&&k<=1000,"flags");
    auto x=readTable<Price>(argv[2],count);
    auto p=readTable<Extra>(argv[5],count);
    vector<Plain> e;
    if(string(argv[3])!="-")e=readTable<Plain>(argv[3],count);
    vector<Short> bound(count,{-3*S,3*S,-3*S,3*S});
    for(int i=0;i<count;i++){
        for(int q=0;q<8;q+=2){
            ensure(-3*S<=x[i][q]&&x[i][q]<=x[i][q+1]&&x[i][q+1]<=3*S,"cube range");
            if(i<3){
                I z=(single||q==6)?-S:-(i+1)*S;
                ensure(x[i][q]==z&&x[i][q+1]==z,"terminal");
                if(q<4){
                    ensure(p[i][q]==z&&p[i][q+1]==z,"outer terminal");
                    bound[i][q]=bound[i][q+1]=z;
                }
            }
        }
        for(I z:p[i])ensure(z>-(I(1)<<45)&&z<(I(1)<<45),"outer range");
        if(!e.empty()){
            auto [l,u]=e[i];
            ensure(-3*E<=l&&l<=u&&u<=3*E,"plain range");
            if(i<3)ensure(l==u&&l==I(x[i][0])*S,"plain terminal");
            else{
                I a=(l+3*E)/S-3*S,b=(u+3*E+S-1)/S-3*S;
                bound[i]={int(max(-3*S,a-S/2)),int(b),int(a),int(min(3*S,b+S/2))};
            }
        }
    }
    auto next=bound;
    vector<Piece> graph(m);
    vector<string> failures(m);
    auto checkErrors=[&](){
        for(auto& f:failures)if(!f.empty())throw runtime_error(f);
    };
    #pragma omp parallel for schedule(dynamic)
    for(int a=1;a<m;a++)graph[a].build(all,a);
    for(int t=0;t<k;t++){
        #pragma omp parallel for schedule(dynamic)
        for(int a=1;a<m;a++)try{graph[a].advance(bound,next);}
            catch(const exception& f){failures[a]=f.what();}
        checkErrors();
        bound.swap(next);
    }
    Verify scanner{x,p,e,bound};
    vector<Totals> scans(m);
    #pragma omp parallel for schedule(dynamic)
    for(int a=1;a<m;a++)try{scans[a]=scanner.scan(graph[a]);}
        catch(const exception& f){failures[a]=f.what();}
    checkErrors();
    Totals t;
    for(auto& r:scans)t.include(r);
    ensure(t.count==(n==1?601:n==2?106552:7953353),"coverage");
    cout<<"n="<<n<<" late="<<single<<" cubeless="<<(!e.empty())<<" preliminary="<<k
        <<" boards="<<t.count<<" arcs="<<t.arcs<<" width="<<t.widest<<"/"<<S
        <<" breakpointTests="<<t.passBreaks<<" offers="<<t.offers<<endl;
}catch(const exception& ex){cerr<<ex.what()<<'\n';return 1;}
