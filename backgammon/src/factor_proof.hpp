#pragma once
// Sparse proof replay for the wide grid. The calling auditor derives
// flags itself. Only previously separated inequalities are inherited.
#include "factor_prices.hpp"
#include <unordered_map>
namespace factor_audit {
using Big=__uint128_t;
constexpr W den=4738381338321616896ULL; // 36^12
static_assert(den==W(36)*36*36*36*36*36*36*36*36*36*36*36);
inline Big read_big(const string &s){
    Big x=0;
    need(!s.empty(),"delta");
    for(char c:s){
        need(c>='0'&&c<='9'&&x<=((~Big(0))-(c-'0'))/10,"delta digit");
        x=x*10+c-'0';
    }
    return x;
}
struct Suffixes {
    const Prices &g;
    int length=-1,prefer=0,count=0;
    U ids[256];
    explicit Suffixes(const Prices &p):g(p){}
    void visit(int x,int y,int first,int d,int e,int remain,int size){
        if(remain){
            auto &l=g.moves[x];
            for(int p=0;p<l.count;p++){
                Edge v=l.steps[p];if(v.die!=d)continue;
                int t=g.landing[y][v.touch];if(t<0)continue;
                visit(v.child,t,first,e,e,remain-1,size+1);
            }
        }
        int high=size==1?first:0;
        if(size<length||(size==length&&high<prefer))return;
        if(size>length||high>prefer){length=size;prefer=high;count=0;}
        need(count<256,"trace bound");
        ids[count++]=g.child(x,y);
    }
    void roll(U id,int d,int e){
        count=0;length=-1;prefer=0;
        int a=id/g.m,b=id%g.m;
        visit(a,b,d,d,e,d==e?4:2,0);
        if(d!=e)visit(a,b,e,e,d,2,0);
        need(count>0,"empty result");
    }
};
struct Precision{
    const Prices &g;
    unordered_map<U,Big> exact;
    explicit Precision(const Prices &prices):g(prices){}
    Big low(U i)const{
        auto p=exact.find(i);return p==exact.end()?Big(den)*g.table[i].l:p->second;
    }
    Big high(U i)const{
        auto p=exact.find(i);return p==exact.end()?Big(den)*g.table[i].r:p->second;
    }
    void read(const string &file){
        ifstream f(file);
        need(bool(f),"proof file");
        U prev=0;
        while(f>>ws&&f.peek()!=EOF){
            U i;string a;
            need(bool(f>>i>>a)&&i>prev&&i<U(g.m*g.m)&&i%g.m&&i/U(g.m)&&g.legal(i/g.m,i%g.m),"proof row");
            auto t=g.table[i];
            Big z=read_big(a);
            need(z<=Big(den)*(t.r-t.l),"correction outside enclosure");
            exact.emplace(i,Big(den)*t.l+z);prev=i;
        }
        need(f.eof(),"proof stream");
    }
    // Compute the refined minimum of both endpoints. Choice by
    // (refined upper, raw upper, endpoint ID). Verify against every different ID.
    pair<Big,Big> decide(const Suffixes &set,W &errors,W &changes)const{
        U chosen=set.ids[0],raw=chosen;
        Big l=low(chosen),u=high(chosen);
        for(int t=1;t<set.count;t++){
            U i=set.ids[t];auto v=high(i);
            if(v<u||(v==u&&pair(g.table[i].r,i)<pair(g.table[chosen].r,chosen))){chosen=i;u=v;}
            l=min(l,low(i));
            if(pair(g.table[i].r,i)<pair(g.table[raw].r,raw))raw=i;
        }
        changes+=raw!=chosen;
        for(int t=0;t<set.count;t++){
            U i=set.ids[t];
            if(i!=chosen&&u>low(i)){errors++;break;}
        }
        return {l,u};
    }
    void verify(const vector<vector<Flag>> &marks)const{
        W errors=0,decisions=0,changes=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:errors,decisions,changes)
        for(int y=1;y<g.m;++y){
            Suffixes s{g};
            for(auto [id,mask]:marks.at(y)){
                U bit=1;
                for(int d=0;d<6;d++)for(int e=0;e<=d;e++,bit*=2)if(mask&bit){
                    s.roll(id,d,e);decide(s,errors,changes);decisions++;
                }
            }
        }
        W bad=0;
        // Exact points must satisfy both inequalities, including cycles.
        const Big top=Big(72)*g.bias*den;
        for(auto [id,v]:exact){
            Suffixes s{g};
            Big lower=0,upper=0;W skip=0;
            for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
                s.roll(id,d,e);auto [l,r]=decide(s,bad,skip);
                lower+=(1+(d!=e))*l;upper+=(1+(d!=e))*r;
            }
            bad+=36*v+lower!=top||36*v+upper!=top;
        }
        cout<<"refined="<<exact.size()<<" decisions="<<decisions<<" changed="<<changes
            <<" unsettled="<<errors<<" pointErrors="<<bad<<endl;
        need(!bad&&!errors,"incomplete sparse proof");
        cout<<"certified optimal actions"<<endl;
    }
};
}
