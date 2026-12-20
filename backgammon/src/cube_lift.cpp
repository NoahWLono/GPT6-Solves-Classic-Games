// Attempt exact settlement of checker, double and take comparisons for
// normalized money charts. Solver only. Replay must regenerate all turns.
#include "contact_graph.hpp"
#include <unordered_map>
#include <set>
namespace {
using I=int64_t;
using Z=__int128_t;
constexpr I S=I(1)<<56,D=3656158440062976LL;
constexpr Z scale=Z(S)*D;
using Row=array<I,8>;
int swapR(int r){return r<2?1-r:r;}
struct Partial {
    Boards g;
    vector<Row> db;
    vector<int8_t> seen;
    unordered_map<int,Z> values;
    vector<pair<int,int>> conflicts;
    set<int> offerConflicts,takeConflicts;
    I checks[4]{},offers[4]{},take=0,unequal=0,offerStrict=0;
    int maxDepth=0;
    Partial(int n,const string& path):g(n),db(g.N*g.N),seen(4*db.size()) {
        ifstream f(path,ios::binary);
        if(!f.read((char*)db.data(),db.size()*sizeof(Row)) || f.peek()!=EOF)
            throw invalid_argument("size");
        bool single=db[1][0]==-S;
        for(int a=1;a<g.N;++a)for(int b=1;b<g.N;++b){
            auto &x=db[a*g.N+b];
            for(int r=0;r<8;r+=2){
                if(single || r==6 || !g.side[a][3-g.n]) x[r]=max(x[r],-S);
                if(single || r==6 || !g.side[b][3-g.n]) x[r+1]=min(x[r+1],S);
            }
        }
        for(auto &x:db) for(int r=0;r<8;r+=2)
            if(x[r]<-3*S || x[r]>x[r+1] || x[r+1]>3*S)throw invalid_argument("range");
    }
    I low(int i)const{return db[i/4][2*(i%4)];}
    I high(int i)const{return db[i/4][2*(i%4)+1];}
    void moves(int s,vector<uint32_t>& edges)const{
        edges.clear();
        Generator gen(g);
        gen.emit(s/g.N,s%g.N,edges);
    }
    // All candidate values are scaled by 2^56 * 36^10.
    bool roll(const vector<uint32_t>& edges,int r,Z &v,int depth) {
        int k=swapR(r);
        auto p=edges.data();
        Z total=0;
        for(int w:weights) {
            auto end=p+(*p>>24);
            int c=4*(*p&mask)+k;
            for(auto q=p+1;q<end;q++) {
                int u=4*(*q)+k;
                if(high(u)<high(c))c=u;
            }
            Z best;
            if(!exact(c,best,depth+1))return false;
            while(p!=end) {
                int i=4*(*p++&mask)+k;
                if(i==c || Z(low(i))*D>=best) continue;
                Z v;
                if(!exact(i,v,depth+1))return false;
                best=min(v,best);
            }
            total-=w*best;
        }
        if(total%36)return false;
        v=total/36;
        return true;
    }
    bool offer(int s,Z &v,int depth){
        if(2*low(4*s)>=S){v=scale;return true;}
        if(!exact(4*s,v,depth+1))return false;
        v=min(scale,2*v);
        return true;
    }
    pair<I,I> bounds(const vector<uint32_t>& edges,int r)const{
        auto p=edges.data();
        int k=swapR(r);
        I l=0,u=0;
        for(int w:weights) {
            auto end=p+(*p>>24);
            I a=3*S,b=3*S;
            for(;p!=end;p++) {
                int i=4*(*p&mask)+k;
                a=min(a,low(i));b=min(b,high(i));
            }
            l-=w*b;u-=w*a;
        }
        return {l,u};
    }
    bool exact(int i,Z &x,int depth) {
        I l=low(i),u=high(i);
        if(l==u){x=Z(l)*D;return true;}
        if(seen[i]==1){x=values.at(i);return true;}
        if(seen[i] || depth>32)return false;
        maxDepth=max(maxDepth,depth);
        int s=i/4,r=i%4;
        seen[i]=-1;
        vector<uint32_t> edges;
        moves(s,edges);
        bool ok;
        if(!r)ok=roll(edges,0,x,depth);
        else {
            auto [a,b]=bounds(edges,r);
            Z lo=Z(36)*min(S,2*low(4*s)),hi=Z(36)*min(S,2*high(4*s));
            if(b<=lo)ok=offer(s,x,depth);
            else if(hi<=a)ok=roll(edges,r,x,depth);
            else {
                Z z=0;
                ok=offer(s,z,depth) && roll(edges,r,x,depth);
                if(ok)x=max(x,z);
            }
        }
        if(!ok)return false;
        if(x<Z(l)*D||x>Z(u)*D)throw logic_error("out of range at "+to_string(i));
        values[i]=x;seen[i]=1;return true;
    }
    void examine(int s,const vector<uint32_t>& edges) {
        if(2*low(4*s)<S && 2*high(4*s)>S) {
            take++;Z z;
            if(!exact(4*s,z,0))takeConflicts.insert(s);
        }
        Z minOffer=Z(36)*min(S,2*low(4*s)),maxOffer=Z(36)*min(S,2*high(4*s));
        I lowRoll[4]{},highRoll[4]{};
        auto p=edges.data();
        for(int w:weights) {
            auto end=p+(*p>>24);
            int head=*p&mask;
            I lo[4],hi[4];
            int best[4];
            for(int k=0;k<4;k++){best[k]=head;lo[k]=db[head][2*k];hi[k]=db[head][2*k+1];}
            for(auto q=p+1;q!=end;q++)for(int k=0;k<4;k++){
                lo[k]=min(lo[k],db[*q][2*k]);
                if(db[*q][2*k+1]<hi[k]){hi[k]=db[*q][2*k+1];best[k]=*q;}
            }
            for(int k=0;k<4;k++) {
                int r=swapR(k);
                lowRoll[r]-=w*hi[k];highRoll[r]-=w*lo[k];
                bool close=false;
                for(auto q=p;q!=end;q++){
                    int a=*q&mask;
                    if(a!=best[k] && db[a][2*k]<hi[k]){
                        close=true;
                        int i=4*best[k]+k,j=4*a+k;
                        Z x,y;
                        bool ok=exact(i,x,0);
                        if(exact(j,y,0) && ok)unequal+=x!=y;
                        else conflicts.emplace_back(min(i,j),max(i,j));
                    }
                }
                checks[r]+=close;
            }
            p=end;
        }
        for(int r=1;r<4;r++)if(maxOffer>lowRoll[r] && minOffer<highRoll[r]){
            offers[r]++;
            Z x,y;
            if(!offer(s,x,0) || !roll(edges,r,y,0))offerConflicts.insert(4*s+r);
            else offerStrict+=x!=y;
        }
    }
    void run(const string& path) {
        vector<uint32_t> edges;
        for(int a=1;a<g.N;a++){
            for(int b=1;b<g.N;b++)if(g.valid(a,b)){
                int s=a*g.N+b;
                moves(s,edges);
                examine(s,edges);
            }
            if(!(a%512))cerr<<"side="<<a<<" exact="<<values.size()<<" conflicts="<<conflicts.size()<<endl;
        }
        sort(conflicts.begin(),conflicts.end());
        conflicts.erase(unique(conflicts.begin(),conflicts.end()),conflicts.end());
        ofstream out(path);
        for(size_t i=0;i<seen.size();++i)if(seen[i]==1){
            Z correction=values.at(i)-Z(low(i))*D;
            if(correction<0||correction>INT64_MAX)throw logic_error("cannot store offset");
            out<<i<<" "<<I(correction)<<"\n";
        }
        out.close();if(!out)throw runtime_error("write");
        ofstream fail(path+".open");
        for(auto [a,b]:conflicts)fail<<"checker "<<a<<" "<<b<<"\n";
        for(int i:offerConflicts)fail<<"offer "<<i<<"\n";
        for(int s:takeConflicts)fail<<"take "<<4*s<<"\n";
        fail.close();if(!fail)throw runtime_error("write");
        for(int r=0;r<4;r++)cout<<"r="<<r<<" closeChoice="<<checks[r]<<" closeOffer="<<offers[r]<<"\n";
        cout<<"closeTake="<<take<<" exact="<<values.size()<<" maxDepth="<<maxDepth
            <<" unequal="<<unequal<<" offerStrict="<<offerStrict<<"\n";
        cout<<"unresolved choice="<<conflicts.size()<<" offer="<<offerConflicts.size()
            <<" take="<<takeConflicts.size()<<"\n";
    }
};
}
int main(int argc,char**argv) try {
    if(argc!=4)throw invalid_argument("cube_lift N fine.raw refinements.txt");
    Partial(stoi(argv[1]),argv[2]).run(argv[3]);
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
