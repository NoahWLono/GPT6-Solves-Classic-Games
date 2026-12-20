// Replay the score plan and all interval inequalities with an independent
// count-vector walker. Dice permutations have the same legal endpoint set.
#include "score_rules.hpp"
#include "audit_turns.hpp"
#include <iostream>
#include <numeric>
#include <limits>
#include <deque>
#include <memory>
namespace chapters_audit {
using namespace independent;
using I=int64_t;
using Wide=__int128_t;
constexpr I unit=I(1)<<56;
struct Range {
    I lo,hi;
    Range negative()const{return {-hi,-lo};}
};
static_assert(sizeof(Range)==16 && endian::native==endian::little);
struct Table : Plan{
    int m;
    vector<Men> men;
    vector<Range> data,opening;
    int stride;
    Walker walker;
    I bound;
    // Optional tighter policy enclosure at 1-away post-Crawford.
    // No tightening is trusted without the extra inequalities below.
    int leader=0,trailer=0;
    Range fixed(int t,int id)const{
        auto v=row(id)[t];
        if(id>=3){
            if(t==leader&&men[id/m].count[0])v.lo=max(I(0),v.lo);
            if(t==trailer&&men[id%m].count[0])v.hi=min(I(0),v.hi);
        }
        require(v.lo<=v.hi,"empty profile range");
        return v;
    }
    Range* row(int id){return data.data()+size_t(id)*stride;}
    const Range* row(int id)const{return data.data()+size_t(id)*stride;}
    Range pay(int c) const {return c>0?opening[c]:Range{-unit*c,-unit*c};}
    Range toss(int i)const{
        int j=laws[i].other;
        if(j==i)return {0,0};
        Men a;a.slots=n;
        for(int p=25-n;p<25;p++)a.put(p);
        Men b=a;
        I low=0,high=0;
        for(int d=1;d<=6;d++)for(int e=1;e<=6;e++)if(d!=e){
            auto options=walker.legal(a,b,d,e);
            int sign=d>e?1:-1,k=sign==1?j:i;
            I left=3*unit,right=3*unit;
            for(int l=0;l<options.count;l++){
                auto v=row(options.ends[l])[k];
                left=min(left,v.lo);right=min(right,v.hi);
            }
            low+=(sign==1?-right:left);
            high+=(sign==1?-left:right);
        }
        return {low/30-(low%30<0),high/30+(high%30>0)};
    }
    explicit Table(Path d) :Plan(d),men(sides(n)),stride(fields+1),walker{int(men.size())}{
        m=walker.m;
        if(game=="match"&&cap>=2){
            leader=index.at({1,2,1,1,0});
            trailer=index.at({2,1,1,1,0});
            require(leader!=trailer&&laws[leader].other==trailer,"post-Crawford labels");
        }
        bound=unit*(rate==1?1:3);
        vector<Range> buf(m*m);
        data.resize(buf.size()*stride);
        opening.resize(stride);
        for(int i=1;i<=fields;i++){
            ifstream f(dir/("v"+to_string(i)),ios::binary);
            require(f.read((char*)buf.data(),buf.size()*sizeof(Range))&&f.peek()==EOF,"table size");
            for(int k=0;k<m*m;k++){
                auto v=buf[k];
                require(-bound<=v.lo&&v.lo<=v.hi&&v.hi<=bound,"range");
                row(k)[i]=v;
            }
        }
        // In earlier opening expressions, only legal rows are used.
        // Terminal labels 0..2 are viewed in the opponent's signs.
        for(int i=1;i<=fields;){
            int j=laws[i].other;
            for(int k=i;k<=j;k++)for(int u=0;u<3;u++)
                row(u)[laws[k].other]=pay(laws[k].win[u]).negative();
            auto v=toss(i);
            opening[i]=v;opening[j]=v.negative();
            i=j+1;
        }
    }
};
#include "score_proof.hpp"
struct Totals{
    I scores=0,failed=0,offers=0,rolls=0,cubeOverlap=0,replyOverlap=0,playOverlap=0,wide=0,point=0;
    void add(const Totals& x){
        scores+=x.scores;failed+=x.failed;offers+=x.offers;rolls+=x.rolls;
        cubeOverlap+=x.cubeOverlap;replyOverlap+=x.replyOverlap;
        playOverlap+=x.playOverlap;wide=max(wide,x.wide);point+=x.point;
    }
};
struct Scan {
    const Table& tab;
    vector<Range> roll,best;
    vector<I> runner;
    vector<int> choice;
    Algebra* proof;
    explicit Scan(const Table& t,Algebra* alg):tab(t),roll(t.stride),best(t.stride),runner(t.stride),choice(t.stride),proof(alg){}
    void test(int a,int b,Totals* totals){
        auto x=tab.men[a],y=tab.men[b];
        Range post[2]{};
        bool sharpen=proof&&tab.leader;
        fill(roll.begin(),roll.end(),Range{0,0});
        const int D=tab.fields;
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            int w=d==e?1:2;
            auto plays=tab.walker.legal(x,y,d,e);
            auto first=plays.ends[0];
            const auto *start=tab.row(first);
            for(int i=1;i<=D;i++){
                best[i]=start[i];runner[i]=3*unit;choice[i]=first;
            }
            for(int p=1;p<plays.count;p++){
                int end=plays.ends[p];
                const auto *alt=tab.row(end);
                for(int i=1;i<=D;i++){
                    if(choice[i]==end)continue;
                    auto z=alt[i];
                    if(z.hi<best[i].hi||(z.hi==best[i].hi&&end<choice[i])){
                        runner[i]=min(runner[i],best[i].lo);
                        best[i]=z;choice[i]=end;
                    }else runner[i]=min(runner[i],z.lo);
                }
            }
            // Duplicated endpoints do not count as alternate actions.
            if(sharpen)for(int q=0;q<2;q++){
                int k=q?tab.leader:tab.trailer;
                auto z=tab.fixed(k,choice[k]);
                post[q].lo-=w*z.hi;
                post[q].hi-=w*z.lo;
            }
            for(int i=1;i<=D;i++){
                roll[i].lo-=w*best[i].hi;
                roll[i].hi-=w*min(best[i].lo,runner[i]);
                if(runner[i]<best[i].hi){
                    totals[tab.laws[i].other].playOverlap+=w;
                    if(proof)for(int p=0;p<plays.count;p++){
                        int j=plays.ends[p];
                        if(j!=choice[i]&&tab.row(j)[i].lo<best[i].hi)
                            proof->compare(i,choice[i],j);
                    }
                }
            }
        }
        auto coord=tab.row(a*tab.m+b);
        for(int i=1;i<=D;i++){
            auto& info=totals[i];
            auto v=coord[i];
            const auto& law=tab.laws[i];
            auto r=roll[law.other];
            Wide lo=r.lo,hi=r.hi;
            if(sharpen&&(i==tab.leader||i==tab.trailer)){
                int id=a*tab.m+b;
                auto goal=tab.fixed(i,id),actual=post[i==tab.trailer];
                if(proof->offer(i,id,r)){
                    auto z=proof->take(i,id)?tab.fixed(law.accept,id):tab.pay(law.win[0]);
                    require(tab.rate==1,"post-Crawford scale");
                    actual={36*z.lo,36*z.hi};
                }
                require(36*goal.lo<=actual.lo&&actual.hi<=36*goal.hi,"policy barrier");
                proof->sharper+=goal.lo!=v.lo||goal.hi!=v.hi;
            }
            if(law.accept){
                auto take=coord[law.accept],pass=tab.pay(law.win[0]);
                I tl=tab.rate*take.lo,th=tab.rate*take.hi;
                if(tl<pass.hi&&pass.lo<th){
                    ++info.replyOverlap;
                    if(proof)proof->reply(i,a*tab.m+b);
                }
                Wide l=Wide(36)*min(pass.lo,tl),h=Wide(36)*min(pass.hi,th);
                if(l>=hi)++info.offers;
                else if(lo>=h)++info.rolls;
                else {
                    ++info.cubeOverlap;
                    if(proof)proof->cube(i,a*tab.m+b);
                }
                if(proof){
                    bool give=proof->offer(i,a*tab.m+b,r);
                    // At a chosen offer, the responder minimizes the upper
                    // valuation. The true lower input is at least l.
                    info.failed+=36*v.lo>(give?l:lo);
                    if(give&&lo>=h&&h<hi)++info.failed;
                    if(!give&&hi<=l&&l>lo)++info.failed;
                }
                lo=max(lo,l);hi=max(hi,h);
            }
            info.failed+=!(36*v.lo<=lo && hi<=36*v.hi);
            info.wide=max(info.wide,v.hi-v.lo);
            info.point+=v.hi==v.lo;
            ++info.scores;
        }
    }
};
void verify(Path dir,I tolerance,bool exact){
    Table tab(dir);
    cout<<"mode="<<tab.game<<" limit="<<tab.cap<<" n="<<tab.n<<" contexts="<<tab.count
        <<" fields="<<tab.fields<<" unit="<<unit<<"\n";
    vector<vector<Totals>> parts(tab.m,vector<Totals>(tab.stride));
    unique_ptr<Algebra> proof;
    if(exact)proof=make_unique<Algebra>(tab);
    #pragma omp parallel if(!exact)
    {
        Scan scan(tab,proof.get());
        #pragma omp for schedule(dynamic,1)
        for(int a=1;a<tab.m;a++){
            auto mask=mirror(tab.men[a]);
            for(int b=1;b<tab.m;b++)if(!(tab.men[b].used&mask))
                scan.test(a,b,parts[a].data());
        }
    }
    Totals all;
    I live=tab.n==1?601:tab.n==2?106552:7953353;
    for(int i=1;i<=tab.fields;i++){
        Totals t;
        for(auto& p:parts)t.add(p[i]);
        require(t.scores==live,"board count");
        auto w=tab.opening[i];
        cout<<"table="<<i<<" toss="<<w.lo<<","<<w.hi<<" width="<<t.wide
            <<" point="<<t.point<<" double="<<t.offers<<" roll="<<t.rolls
            <<" cubeOverlap="<<t.cubeOverlap<<" replyOverlap="<<t.replyOverlap
            <<" moveOverlap="<<t.playOverlap<<" failed="<<t.failed<<"\n";
        all.add(t);
    }
    cout<<"live="<<live<<" uniqueEntries="<<all.scores<<" contextualEntries="<<live*tab.count
        <<" orderedMoves="<<all.scores*36<<" contextualMoves="<<live*tab.count*36
        <<" moveOverlap="<<all.playOverlap<<" cubeOverlap="<<all.cubeOverlap
        <<" replyOverlap="<<all.replyOverlap<<" maxWidth="<<all.wide<<" failed="<<all.failed<<"\n";
    require(all.failed==0,"Bellman barrier");
    require(all.wide<=tolerance,"wide interval");
    if(proof){
        cout<<"expanded="<<proof->forms.size()<<" identities="<<proof->proved
            <<" dominance="<<proof->dominance<<" unsettled="<<proof->problems<<" unexpanded="<<proof->unknown<<"\n";
        if(proof->sharper)cout<<"tighterProfile="<<proof->sharper<<"\n";
        for(auto [t,c]:proof->failures)cerr<<"failed_table="<<t<<" count="<<c<<"\n";
        require(!proof->problems,"unsettled action");
    }
}
}
int main(int argc,char** argv)try{
    if(argc<2||argc>4)throw std::invalid_argument("check_chapters directory [max-width-in-2^-56] [exact]");
    bool exact=std::string(argv[argc-1])=="exact";
    if(argc>3&&!exact)throw std::invalid_argument("option");
    chapters_audit::verify(argv[1],argc-int(exact)==3?std::stoll(argv[2]):4096,exact);
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
