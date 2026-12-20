// Estimate information that survives on the oriented cube frontier.
// N small. Test both the singles domain and a game with N original men.
// This profiler deliberately stores dense rows. Do not use it at 15.
#include "bear.hpp"
#include <numeric>
#include <cmath>
#include <iomanip>
using namespace std;
using namespace bg;
namespace {
constexpr int L=17;
using Half=uint16_t;
using Value=array<Half,L>;
using Data=array<Value,4>; // opponent-owned, self-owned, center, Jacoby
constexpr int B=46656, Q=1296; // 36^3
void need(bool t){if(!t)throw runtime_error("arithmetic or input");}
Value cash(){Value x{};x[0]=3*Q;return x;}
Value offer(const Value &v,int w){
    // 2+min(1,2(X-2)), clamped to 0 when the alternative dominates
    if(v[0]>=5*Q/2)return cash();
    Value out{};
    if(v[0]<Q)return out;
    unsigned carry=0;
    for(int j=w;j-->0;){
        unsigned c=2*v[j]+carry;
        out[j]=c%B;carry=c/B;
    }
    out[0]-=2*Q;
    return out;
}
int width(const Value &v,int w){
    while(w&&!v[w-1])--w;
    return w==1&&v[0]%Q==0?0:w;
}
constexpr int W[21]={1,2,2,2,2,2,1,2,2,2,2,1,2,2,2,1,2,2,1,2,1};
template<class Get> Data calc(const Edges &r,int w, Get f){
    unsigned total[4][L]={};
    for(int i=0;i<21;i++){
        const Data *first=f(r[i][0]);
        const Value *v[4]={&(*first)[0],&(*first)[1],&(*first)[2],&(*first)[3]};
        for(int j=1;j<int(r[i].size());j++){
            auto &x=*f(r[i][j]);
            for(int l=0;l<4;l++)
                if(x[l][0]<=(*v[l])[0]&&x[l]<*v[l])v[l]=&x[l];
        }
        for(int l=0;l<4;l++)for(int k=0;k<w;k++)
            total[l][k]+=(*v[l])[k]*W[i];
    }
    Data y{};
    for(int l=0;l<4;l++){
        auto p=total[l<2?1-l:l];
        need(!(p[w-1]%36));
        unsigned c=0;
        for(int k=w;k-->0;){
            unsigned a=p[k]/36+(k?(p[k-1]%36)*Q:0)+c;
            if(!k){need(a<=4*Q);y[l][0]=4*Q-a;}
            else{c=(a+B-1)/B;y[l][k]=c*B-a;}
        }
    }
    Value take=offer(y[0],w);
    for(int l=1;l<4;l++)if(y[l]<take)y[l]=take;
    return y;
}
using Histogram=array<long long,12>;
int main_run(int n,int men,int mode){
    need(n>=1&&n<=10&&(men==n||men==15));
    Graph g(n);
    int N=g.boards.size();
    need(2*g.height/3+1<=L);
    vector<int> index(N),rank(N),last(N);
    iota(index.begin(),index.end(),0);
    if(mode)sort(index.begin(),index.end(),[&](int i,int j){
        return pair(g.men[i],i)<pair(g.men[j],j);
    });
    for(int i=0;i<N;i++)rank[index[i]]=i;
    vector<Edges> moves(N);
    for(int i=1;i<N;i++){
        moves[i]=move(g.next[index[i]]);
        for(auto&r:moves[i])for(Id &j:r){
            j=rank[j];need(j<i);last[j]=i;
        }
    }
    int middle=N/2;
    vector<vector<Data>> cols(N);
    vector<Data> x(N);
    vector<Histogram> counts(N);
    cols[0].resize(N);
    for(int j=1;j<N;j++){
        for(int l=0;l<4;l++)cols[0][j][l][0]=l==3||g.men[index[j]]<men?Q:0;
    }
    for(int i=1;i<=middle;i++){
        int w=2*g.depth[index[i]]/3+1;
        x[0]=cols[0][i];
        if(last[i])cols[i].resize(N-i-1);
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(int j=1;j<N;j++)if(j>=i){
                x[j]=calc(moves[i],w,[&](int k){return &cols[k][j-k-(k!=0)];});
            }else if(last[j]>i)x[j]=cols[j][i-j-1];
            #pragma omp for schedule(dynamic,64)
            for(int j=i+1;j<N;j++)if(last[i]){
                cols[i][j-i-1]=calc(moves[j],w,[&](int k){return &x[k];});
            }
        }
        if(last[i]>middle){
            Histogram &h=counts[i];
            for(int j=middle+1;j<N;j++){
                auto &v=cols[i][j-i-1];
                h[0]++;h[1]+=w*2;
                for(int l=0;l<4;l++)h[2+l]+=2*width(v[l],w);
                h[6]+=(v[0]==v[1]?0:2*width(v[1],w));
                h[7]+=(v[2]==v[0]||v[2]==v[1]?0:2*width(v[2],w));
                h[8]+=(v[3]==v[2]||v[3]==v[0]||v[3]==v[1]?0:2*width(v[3],w));
                h[9]+=v[0][0]==Q&&width(v[0],w)==0;
                h[10]+=v[1][0]==Q&&width(v[1],w)==0;
                h[11]+=v[2][0]==Q&&width(v[2],w)==0;
            }
        }
        for(int j=1;j<i;j++)if(last[j]==i)vector<Data>().swap(cols[j]);
    }
    Histogram a{};
    for(auto &h:counts)for(int i=0;i<int(a.size());i++)a[i]+=h[i];
    cout<<"N="<<n<<" men="<<men<<" mode="<<mode<<" count="<<a[0]
        <<" bytes-per-field(fixed actual[4] distinct[B,C,J])";
    for(int i=1;i<9;i++)cout<<' '<<fixed<<setprecision(4)<<double(a[i])/a[0];
    cout<<" exactly-neg-one";
    for(int i=9;i<12;i++)cout<<' '<<double(a[i])/a[0];
    cout<<endl;
    return 0;
}
}
int main(int argc,char**argv){
    if(argc!=4)throw invalid_argument("gauge n men countFirst");
    return main_run(stoi(argv[1]),stoi(argv[2]),stoi(argv[3]));
}
