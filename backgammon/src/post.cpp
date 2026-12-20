// Post-Crawford, two-away versus one-away, after both sides have borne off.
// Verify the sign for each cube response. Evaluate the leader before the roll.
// Check every trailer move conditional on choosing to roll without doubling.
// Requires check_lift with the identical signed singles and sparse inputs.
#include "audit_turns.hpp"
#include <array>
#include <map>
#include <bit>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using namespace independent;
using I=int64_t;
using W=__int128_t;
constexpr I M=I(1)<<56,D=3656158440062976LL;
constexpr W scale=W(M)*D;
struct V {I l,u;};
struct A {W l,u;};
void need(bool b){if(!b)throw runtime_error("input or arithmetic error");}
struct Test: Walker {
    vector<Men> all;
    vector<V> raw;
    vector<I> step;
    vector<A> leader;
    Test(const char*db,const char* corrections):Walker{3276},all(sides(3)),
        raw(m*m),step(m*m,-1),leader(m*m){
        ifstream f(db,ios::binary);
        need(bool(f.read((char*)raw.data(),sizeof(V)*raw.size()))&&f.peek()==EOF);
        for(auto x:raw)need(-3*M<=x.l&&x.l<=x.u&&x.u<=3*M);
        for(int i=0;i<3;i++)need(raw[i].l==-M&&raw[i].u==-M);
        ifstream delta(corrections);
        int last=-1;
        need(bool(delta));
        while(delta>>ws && delta.peek()!=EOF){
            int i;I t;
            need(bool(delta>>i>>t)&&last<i&&i<m*m&&0<=t&&t<=W(D)*(raw[i].u-raw[i].l));
            step[i]=t;last=i;
        }
        need(delta.eof());
        // If the trailer bears off before the leader's first turn, the match
        // is tied. The new tie-break game has exact signed opening value zero.
        for(int i=0;i<3;i++)leader[i]={0,0};
    }
    A equity(int i)const{
        W x=raw[i].l*W(D);
        if(step[i]>=0)return {x+step[i],x+step[i]};
        return {max(-scale,x),min(scale,raw[i].u*W(D))};
    }
    void compute(int i,int j){
        int s=i*m+j;
        Men a=all[i],b=all[j];
        W below=0,above=0;
        bool allTake=true;
        for(int d=1;d<=6;d++)for(int e=d;e<=6;e++){
            auto t=legal(a,b,d,e);
            int k=t.ends[0];
            for(int u=1;u<t.count;u++){
                int y=t.ends[u];
                if(pair(raw[y].u,y)<pair(raw[k].u,k))k=y;
            }
            A v=equity(k);
            int w=1+(d!=e);
            below+=w*max<W>(0,-v.u);
            above+=w*max<W>(0,-v.l);
            allTake&=v.u<=0;
        }
        auto [l,u]=equity(s);
        below=max(below,36*l);
        above=min(above,allTake?36*u:18*(scale+u));
        need(below>=0 && below<=above && above<=36*scale);
        leader[s]={below,above};
    }
    // Express 36 times Z in two ways. The second expression uses
    // 36*s(i) = -sum w*s(k), already certified by check_lift.
    using Form=pair<W,map<int,int>>;
    array<Form,2> forms(int i)const{
        array<Form,2> f;
        auto add=[&](int r,int k,int weight){
            auto [l,u]=equity(k);
            if(l==u)f[r].first+=l*weight;
            else f[r].second[k]+=weight;
        };
        if(i<3)return f;
        add(1,i,36);
        auto a=all[i/m],b=all[i%m];
        for(int d=1;d<=6;d++)for(int e=d;e<=6;e++){
            auto t=legal(a,b,d,e);
            int k=t.ends[0];
            for(int u=1;u<t.count;u++){
                int y=t.ends[u];
                if(pair(raw[y].u,y)<pair(raw[k].u,k))k=y;
            }
            auto [l,h]=equity(k);
            int w=1+(d!=e);
            if(h<=0)add(0,k,-w);
            else {need(l>=0);add(1,k,w);}
        }
        return f;
    }
    bool equal(int i,int j)const{
        auto a=forms(i),b=forms(j);
        for(auto &x:a)for(auto &y:b)if(x==y)return true;
        return false;
    }
    void choices(int i,int j,vector<pair<int,int>>& pending,I &rawCount,I &width)const{
        Men a=all[i],b=all[j];
        W gap=0;
        for(int d=1;d<=6;d++)for(int e=d;e<=6;e++){
            auto t=legal(a,b,d,e);
            int k=t.ends[0];
            W l=leader[k].l;
            for(int u=1;u<t.count;u++){
                int y=t.ends[u];
                l=min(l,leader[y].l);
                if(pair(leader[y].u,y)<pair(leader[k].u,k))k=y;
            }
            gap+=(1+(d!=e))*(leader[k].u-l);
            bool close=false;
            for(int u=0;u<t.count;u++){
                int y=t.ends[u];
                if(y!=k&&leader[y].l<leader[k].u){
                    close=true;
                    pending.emplace_back(min(k,y),max(k,y));
                }
            }
            rawCount+=close;
        }
        width=max(width,I((gap+1296*W(D)-1)/(1296*W(D))));
    }
};
int main(int argc,char **argv) try {
    static_assert(endian::native==endian::little);
    if(argc!=4)throw invalid_argument("post single3.raw points.txt open.txt");
    Test t(argv[1],argv[2]);
    I live=0,take=0,pass=0,unclear=0,zero=0,exactL=0;
    vector<vector<int>> trouble(t.m);
    #pragma omp parallel for schedule(dynamic,2) reduction(+:live,take,pass,unclear,zero,exactL)
    for(int a=1;a<t.m;a++){
        auto occupied=mirror(t.all[a]);
        for(int b=1;b<t.m;b++)if(!(t.all[b].used&occupied)){
            live++;int s=a*t.m+b;
            auto [l,u]=t.equity(s);
            if(u<=0)take++;
            else if(l>=0)pass++;
            else {unclear++;trouble[a].push_back(s);}
            zero+=l==0&&u==0;
            t.compute(a,b);
            exactL+=t.leader[s].l==t.leader[s].u;
        }
    }
    need(live==7953353);
    cout<<"boards="<<live<<" takes="<<take<<" passes="<<pass<<" exactZero="<<zero
        <<" signOpen="<<unclear<<" exactLeader="<<exactL<<endl;
    vector<vector<pair<int,int>>> pending(t.m);
    I close=0,width=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:close) reduction(max:width)
    for(int a=1;a<t.m;a++){
        auto occupied=mirror(t.all[a]);
        for(int b=1;b<t.m;b++)if(!(t.all[b].used&occupied))
            t.choices(a,b,pending[a],close,width);
    }
    vector<pair<int,int>> pairs;
    for(auto &v:pending)pairs.insert(pairs.end(),v.begin(),v.end());
    sort(pairs.begin(),pairs.end());
    pairs.erase(unique(pairs.begin(),pairs.end()),pairs.end());
    ofstream out(argv[3]);
    for(auto &v:trouble)for(auto i:v)out<<"response "<<i<<"\n";
    I open=0;
    for(auto [i,j]:pairs)if(unclear||!t.equal(i,j)){
        out<<"checker "<<i<<" "<<j<<"\n";
        open++;
    }
    out.close();need(bool(out));
    cout<<"orderedDecisions="<<36*live<<" unorderedOverlaps="<<close<<" uniquePairs="<<pairs.size()
        <<" affineTies="<<pairs.size()-open<<" open="<<open
        <<" rolledWidthAtMost="<<width<<"/"<<M<<endl;
    if(unclear||open)throw runtime_error("needs more refinements");
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
