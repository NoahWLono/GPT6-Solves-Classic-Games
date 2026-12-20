// Two away against a one-away post-Crawford leader. This check is
// conditional on check_factor_wide ... late proof=... passing on the
// identical input. Board values use the sign of the current roller.
#include "factor_scan.hpp"
#include "factor_proof.hpp"
#include <map>
#include <tuple>
namespace {
using namespace factor_audit;
using Signed=__int128_t;
using Pair=pair<U,U>;

// Save 36 times the clipped leader price. The table cannot fit twice
// in memory at N=4. Pack only legal entries and their small widths.
struct Column {
    unique_ptr<W[]> low;
    unique_ptr<uint16_t[]> width;
    int size=0;
    void resize(int n){
        size=n;low.reset(new W[n]);width.reset(new uint16_t[n]);
    }
    void put(int i,W l,W u){
        need(i<size&&l<=u&&u<=36*scale&&u-l<=65535,"leader enclosure");
        low[i]=l;width[i]=uint16_t(u-l);
    }
    Interval entry(int i)const{
        need(i<size,"packed column");
        return {low[i],low[i]+width[i]};
    }
};

struct Record {
    W count=0,take=0,pass=0,zeros=0,points=0,overlap=0,width=0,prefix=0;
    void append(const Record& t){
        count+=t.count;take+=t.take;pass+=t.pass;zeros+=t.zeros;points+=t.points;
        overlap+=t.overlap;width=max(width,t.width);prefix+=t.prefix;
    }
};

struct Post:Scan {
    vector<Column> compact;
    vector<vector<Pair>> ties;
    vector<vector<U>> unclear;
    Post(int count):Scan(count,true),compact(m),ties(m),unclear(m){}
    static W minus(W x,W y){return x>y?x-y:0;}
    template<bool leader> Record inspect(int y){
        auto& out=compact[y];
        if constexpr(leader){
            int slots=0;
            for(int x=1;x<m;++x)slots+=legal(x,y);
            out.resize(slots);
        }
        Record s;
        auto db=table.get();
        Suffixes rolls(*this);
        s.prefix=scan(y,[&](int x,const auto& mixed,const Six& two,const Six& four){
            const U id=U(x)*m+y;
            W low=0,high=0;
            bool allTake=true;
            auto add=[&](Choice c,int d,int e){
                const U k=c.best&indexMask;
                Interval v=db[k];
                if(c.rival!=no)v.l=min(v.l,db[c.rival&indexMask].l);
                if constexpr(leader){
                    // max(0,-min s(child)) is decreasing in min s.
                    low+=minus(bias,v.r);
                    high+=minus(bias,v.l);
                    allTake&=v.r<=bias;
                }else{
                    high+=v.r-v.l; // width, not the very large price sum
                    if(c.rival!=no&&db[c.rival&indexMask].l<v.r){
                        ++s.overlap;
                        rolls.roll(id,d,e);
                        bool found=false,other=false;
                        for(int a=0;a<rolls.count;a++){
                            U i=rolls.ids[a];
                            found|=i==k;
                            need(PairRank(k)<=PairRank(i),"declined minimum");
                            if(i!=k&&db[i].l<v.r){
                                ties[y].emplace_back(k,i);
                                other=true;
                            }
                        }
                        need(found&&other,"rival replay");
                    }
                }
            };
            for(int d=0;d<6;d++)for(int e=0;e<d;e++)add(mixed[key[d][e]],d,e);
            low*=2;high*=2;
            for(int d=0;d<6;d++)add(four[d].best==no?two[d]:four[d],d,d);
            if constexpr(leader){
                auto [l,r]=db[id];
                need(1<=l&&l<=r&&r<=bias+scale,"single range");
                if(r<=bias)s.take++;
                else if(l>=bias)s.pass++;
                else unclear[y].push_back(id);
                s.zeros+=l==bias&&r==bias;
                low=max(low,36*minus(l,bias));
                high=min(high,allTake?36*minus(r,bias):18*(r-1));
                out.put(s.count,low,high);
                s.points+=low==high;
                s.width=max(s.width,high-low);
            }else s.width=max(s.width,high);
            ++s.count;
        });
        return s;
    }
    pair<W,U> PairRank(U z)const{return {table[z].r,z};}

    template<bool leader> Record stage(){
        Record total;
        auto t=Clock::now();
        for(int j=n;j>=0;j--){
            auto &which=bars[j];
            #pragma omp parallel
            {
                Record part;
                #pragma omp for schedule(dynamic,1)
                for(int i=0;i<int(which.size());i++)if(which[i])part.append(inspect<leader>(which[i]));
                #pragma omp critical
                total.append(part);
            }
            cout<<(leader?"leader":"declined")<<" bars="<<j<<" live="<<total.count
                <<" overlap="<<total.overlap<<" elapsed="<<chrono::duration<double>(Clock::now()-t).count()<<endl;
        }
        need(total.count==live,"board coverage");
        return total;
    }
    void overwrite(){
        #pragma omp parallel for schedule(dynamic,4)
        for(int y=1;y<m;y++){
            auto& c=compact[y];
            int i=0;
            for(int x=1;x<m;x++)if(legal(x,y))table[U(x)*m+y]=c.entry(i++);
            need(i==c.size,"column size");
            c=Column{};
        }
        // A single by the trailer starts a tied match.
        for(int i=0;i<3;i++)table[i]={0,0};
    }
    using Form=pair<Signed,map<U,int>>;
    struct Expansion {
        Signed low=0,high=0;
        array<Form,2> affine{};
    };
    Expansion forms(U i,const Precision& p)const{
        Expansion out;
        if(i<3)return out;
        const Signed start=Signed(bias)*den;
        auto add=[&](int mode,U j,int weight){
            auto &[z,terms]=out.affine[mode];
            if(p.low(j)==p.high(j))z+=weight*(Signed(p.low(j))-start);
            else terms[j]+=weight;
        };
        add(1,i,36);
        Suffixes r(*this);
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
            r.roll(i,d,e);
            auto rank=[&](U j){return tuple{p.high(j),table[j].r,j};};
            U k=r.ids[0];
            for(int t=1;t<r.count;t++)if(rank(r.ids[t])<rank(k))k=r.ids[t];
            for(int t=0;t<r.count;t++)if(k!=r.ids[t])
                need(p.high(k)<=p.low(r.ids[t]),"uncertified checker policy");
            const int w=1+(d!=e);
            Signed l=Signed(p.low(k))-start,h=Signed(p.high(k))-start;
            if(h<=0){
                add(0,k,-w);out.low-=w*h;out.high-=w*l;
            }else{
                need(l>=0,"uncertain sign in form");
                add(1,k,w);
            }
        }
        return out;
    }
    bool compare(U i,U j,const Precision& p,W& affine)const{
        auto a=forms(i,p),b=forms(j,p);
        if(a.high<=b.low)return true;
        for(auto& s:a.affine)for(auto& t:b.affine)if(s==t){affine++;return true;}
        return false;
    }

    void test(const string& path,const string& proof,const string& log){
        open(path);
        prepare();
        auto a=stage<true>();
        cout<<"leaderPoints="<<a.points<<" numeratorWidth="<<a.width<<" denominator=36*"<<scale
            <<" rawZero="<<a.zeros<<" prefixes="<<a.prefix<<endl;
        overwrite();
        auto b=stage<false>();
        cout<<"ordered="<<36*b.count<<" overlaps="<<b.overlap<<" prefixes="<<b.prefix
            <<" conditionalWidth="<<b.width<<"/(1296*"<<scale<<")"<<endl;
        need(a.prefix==b.prefix,"prefix tally");
        pool.reset();table.reset();
        vector<Pair> pending;
        for(auto& row:ties)pending.insert(pending.end(),row.begin(),row.end());
        sort(pending.begin(),pending.end());
        pending.erase(unique(pending.begin(),pending.end()),pending.end());
        open(path);
        Precision p(*this);
        p.read(proof);
        ofstream bad(log);
        W signOpen=0,openPairs=0,affine=0;
        for(auto& row:unclear)for(U id:row){
            if(p.high(id)<=Big(bias)*den)a.take++;
            else if(p.low(id)>=Big(bias)*den)a.pass++;
            else {bad<<"sign "<<id<<"\n";signOpen++;}
        }
        need(a.take+a.pass+signOpen==live,"response tally");
        vector<uint8_t> passed(pending.size());
        #pragma omp parallel for schedule(dynamic,16) reduction(+:affine)
        for(size_t j=0;j<pending.size();j++)
            passed[j]=compare(pending[j].first,pending[j].second,p,affine);
        for(size_t j=0;j<pending.size();j++)if(!passed[j]){
            bad<<"pair "<<pending[j].first<<' '<<pending[j].second<<'\n';openPairs++;
        }
        bad.close();need(bool(bad),"output");
        cout<<"boards="<<a.count<<" take="<<a.take<<" pass="<<a.pass<<" signOpen="<<signOpen
            <<" pairs="<<pending.size()<<" affine="<<affine<<" unsettled="<<openPairs<<endl;
        need(!signOpen&&!openPairs,"needs refinement");
        cout<<"post-Crawford replay passed subject to the matching single policy proof"<<endl;
    }
};
}
int main(int argc,char** argv)try{
    need(argc==5,"factor_post N lateBase lateProof unresolvedFile");
    Post t(stoi(argv[1]));
    t.test(argv[2],argv[3],argv[4]);
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
