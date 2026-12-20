// Score and finite-cube layers. Each layer is a pair of mutually dependent
// roller orientations. Within a pair use outward rounding in pip bands.
// Save just the barriers. The verifier needs no sweep trace or retained graph.
#include "contact_graph.hpp"
#include <filesystem>
#include <numeric>
namespace {
using I=int64_t;
using Path=filesystem::path;
constexpr I S=I(1)<<56;
struct Box {
    I l,h;
    Box operator-() const {return {-h,-l};}
    bool operator==(const Box&) const=default;
};
static_assert(sizeof(Box)==16 && endian::native==endian::little);
I down(I x, int y){return (x-I(x<0)*(y-1))/y;}
Box divide(Box x,int y){return {down(x.l,y),-down(-x.h,y)};}
Box cheaper(Box x,Box y){return {min(x.l,y.l),min(x.h,y.h)};}
constexpr int span=5,bands=150/span+1;
struct Part {
    vector<uint32_t> states,edges;
};
using Graph=array<vector<Part>,bands>;

struct BoardSet : Boards {
    Graph g;
    uint64_t nodes=0,words=0;
    int start;
    explicit BoardSet(int n):Boards(n) {
        Side opening{};
        for(int i=0;i<n;i++)opening[2-i]=24-i;
        start=id[key(opening)]*(N+1);
        vector<int> pips;
        for(auto a:side)pips.push_back(accumulate(a.begin(),a.end(),0));
        for(auto& band:g)band.resize(N);
        #pragma omp parallel for schedule(dynamic)
        for(int a=1;a<N;a++){
            Generator moves(*this);
            for(int b=1;b<N;b++)if(valid(a,b)){
                auto& part=g[(pips[a]+pips[b])/span][a];
                part.states.push_back(a*N+b);
                moves.emit(a,b,part.edges);
            }
            for(auto& band:g){
                band[a].states.shrink_to_fit();
                band[a].edges.shrink_to_fit();
            }
        }
        for(auto& band:g){
            erase_if(band,[](const Part& p){return p.states.empty();});
            for(const auto& p:band){nodes+=p.states.size();words+=p.edges.size();}
        }
    }
};
struct Rule {
    int opp=0;
    array<int,3> win{};
    int take=0;
};
struct Spec {
    Path dir;
    int n,limit,count,rate;
    string mode;
    vector<Rule> laws;
    vector<Box> fresh;
    explicit Spec(Path dir):dir(dir){
        string magic;
        ifstream plan(dir/"plan");
        int keys;
        if(!(plan>>magic>>n>>mode>>limit>>keys>>count)||magic!="DSCH1"||
            count<1||keys<1||n<1||n>3||limit<1)throw invalid_argument("plan");
        rate=mode=="match"?1:2;
        for(int k=0,tmp;k<keys;++k)for(int p=0;p<6;p++)if(!(plan>>tmp))throw invalid_argument("context");
        laws.resize(count+1);fresh.resize(count+1);
        for(int i=1;i<=count;i++){
            int line;
            auto& a=laws[i];
            if(!(plan>>line>>a.opp>>a.win[0]>>a.win[1]>>a.win[2]>>a.take)||
                line!=i||a.opp<1||a.opp>count||abs(i-a.opp)>1||a.take<0||a.take>=min(i,a.opp))
                throw invalid_argument("layer");
            for(int w:a.win)if(w< -3||w>=min(i,a.opp))throw invalid_argument("award");
        }
        for(int i=1;i<=count;i++)if(laws[laws[i].opp].opp!=i)throw invalid_argument("opposite");
    }
    Path file(int i) const {return dir/("v"+to_string(i));}
    Box award(int k) const {return k>0?fresh[k]:Box{-k*S,-k*S};}
    vector<Box> read(int i,int size)const{
        vector<Box> v(size);
        ifstream f(file(i),ios::binary);
        if(!f.read((char*)v.data(),size*sizeof(Box))||f.peek()!=EOF)throw invalid_argument("input size");
        for(auto w:v)if(w.l< -3*S||w.h>3*S||w.h<w.l)throw invalid_argument("input range");
        return v;
    }
    void write(int i,const vector<Box>& v)const {
        Path path=file(i),tmp=path.string()+".partial";
        ofstream f(tmp,ios::binary);
        f.write((const char*)v.data(),sizeof(Box)*v.size());
        f.close();
        if(!f)throw runtime_error("save");
        filesystem::rename(tmp,path);
    }
};
struct Stats {
    uint64_t checked=0,kept=0,changed=0;
    I width=0;
    void merge(const Stats& s){
        checked+=s.checked;kept+=s.kept;changed+=s.changed;width=max(width,s.width);
    }
};
template<int M> using Pair=array<Box,M>;
template<int M> struct Update {
    uint32_t id;
    Pair<M> cell;
};
template<int M> struct Solver{
    using Cell=Pair<M>;
    Spec& spec;
    int first;
    const BoardSet& boards;
    vector<Cell> v,offers;
    I missing;
    Solver(Spec& spec,int first,const BoardSet& boards):spec(spec),first(first),boards(boards),
        v(boards.N*boards.N),missing((spec.rate==1?1:3)*S){}
    void init(bool load){
        if(!load)offers.resize(v.size());
        for(int i=0;i<M;i++){
            auto a=spec.laws[first+i];
            if(load){
                auto w=spec.read(first+i,v.size());
                for(size_t k=0;k<v.size();k++)v[k][i]=w[k];
            }else{
                // A cash never yields more than one current stake. A
                // single is the largest rolled win against a side with men
                // already off, or when all three award codes equal one.
                bool flat=a.win[0]==-1&&a.win[1]==-1&&a.win[2]==-1;
                for(int k=0;k<boards.N*boards.N;k++){
                    auto cost=[&](int own){
                        return flat||!boards.side[own][3-boards.n]?S:missing;
                    };
                    v[k][i]={-cost(k/boards.N),cost(k%boards.N)};
                }
                if(a.take){
                    auto w=spec.read(a.take,v.size());
                    Box pass=spec.award(a.win[0]);
                    for(size_t k=0;k<w.size();k++)
                        offers[k][i]=cheaper(pass,{w[k].l*spec.rate,w[k].h*spec.rate});
                }else for(auto& x:offers)x[i]={-missing,-missing};
            }
        }
        for(int i=0;i<M;i++)
            for(int s=0;s<3;s++)v[s][M-1-i]=-spec.award(spec.laws[first+i].win[s]);
    }
    // A surviving action can still minimize at least one orientation.
    // Within a turn the copied edge list never overtakes unread words.
    Stats band(Part& p,vector<Update<M>>& tmp)const{
        Stats stats;
        tmp.clear();
        auto* in=p.edges.data();
        auto* out=in;
        size_t keep=0;
        for(auto id:p.states){
            auto* base=out;
            Cell total{};
            for(auto weight:weights){
                auto* begin=in;
                auto* end=begin+(*in>>24);
                uint32_t first=*in++&mask;
                Cell best=v[first];
                if(in==end)*out++=first|(1u<<24);
                else{
                    *begin=first;
                    while(in!=end){
                        const auto& y=v[*in++];
                        for(int j=0;j<M;j++)best[j]=cheaper(best[j],y[j]);
                    }
                    auto* start=out;
                    for(auto* q=begin;q!=end;q++){
                        auto u=*q;
                        bool candidate=false;
                        for(int j=0;j<M;j++)candidate|=v[u][j].l<=best[j].h;
                        if(candidate)*out++=u;
                    }
                    if(out==start)throw logic_error("empty list");
                    *start|=uint32_t(out-start)<<24;
                }
                for(int j=0;j<M;j++){
                    total[j].l-=weight*best[M-1-j].h;
                    total[j].h-=weight*best[M-1-j].l;
                }
            }
            Cell result;
            I width=0;
            for(int j=0;j<M;j++){
                auto r=divide(total[j],36);
                const Box& z=offers[id][j];
                auto w=v[id][j];
                // In match play include the value of doubling whenever
                // strict separation does not rule out offering. This
                // permits a uniform early offer on certified ties.
                I lower=max(r.l,z.l);
                if(spec.rate==1&&36*z.h>total[j].l)lower=z.l;
                Box x{max(w.l,lower),min(w.h,max(r.h,z.h))};
                if(x.h<x.l)throw logic_error("inverted bounds");
                result[j]=x;
                width=max(width,x.h-x.l);
            }
            ++stats.checked;
            stats.width=max(stats.width,width);
            if(v[id]!=result){++stats.changed;tmp.push_back({id,result});}
            if(width>0)p.states[keep++]=id;
            else out=base;
        }
        stats.kept=out-p.edges.data();
        p.states.resize(keep);p.edges.resize(stats.kept);
        return stats;
    }
    void solve(){
        Graph work=boards.g;
        vector<vector<Update<M>>> pending(boards.N);
        vector<Stats> local(boards.N);
        auto start=chrono::steady_clock::now();
        int steps=0;
        Stats agg;
        do {
            agg={};
            #pragma omp parallel
            {
                for(auto& slice:work){
                    // Simultaneous reads, then a barrier, then disjoint writes.
                    #pragma omp for schedule(dynamic,4)
                    for(size_t p=0;p<slice.size();p++)
                        local[p].merge(band(slice[p],pending[p]));
                    #pragma omp for schedule(static)
                    for(size_t p=0;p<slice.size();p++)
                        for(auto& u:pending[p])v[u.id]=u.cell;
                }
            }
            for(auto& t:local){agg.merge(t);t={};}
            ++steps;
            if(steps%20==0||steps==1||agg.width<=128||!agg.changed)
                cerr<<"id="<<first<<" sweeps="<<steps<<" width="<<agg.width
                  <<" active="<<agg.checked<<" kept="<<agg.kept<<" seconds="
                  <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
            if(steps>=1000)throw runtime_error("iteration budget");
        }while(agg.width>128 && agg.changed);
    }
    void publish(bool load){
        if(!load){
            for(int i=0;i<M;i++){
                vector<Box> out(v.size());
                for(auto& band:boards.g)for(auto& p:band)
                    for(auto k:p.states)out[k]=v[k][i];
                spec.write(first+i,out);
            }
        }
        // Condition on unequal dice. A given unordered pair and opening
        // roller have probability 1/30. No offer before the first move.
        Generator gen(boards);vector<uint32_t> menu;
        gen.emit(boards.start/boards.N,boards.start%boards.N,menu);
        auto in=menu.begin();
        Box t{};
        for(int w:weights){
            auto end=in+(*in>>24);
            auto best=v[*in++&mask];
            while(in!=end){
                auto x=v[*in++];
                for(int j=0;j<M;j++)best[j]=cheaper(best[j],x[j]);
            }
            if(w==2 && M==2){
                t.l+=best[0].l-best[1].h;
                t.h+=best[0].h-best[1].l;
            }
        }
        auto p=divide(t,30);
        spec.fresh[first]=p;
        spec.fresh[first+M-1]=-p;
        cerr<<"saved="<<first<<" channels="<<M<<" fresh="<<p.l<<","<<p.h<<" loaded="<<load<<"\n";
    }
};
template<int M>
void run(Spec& model,int i,const BoardSet& graph,bool resume){
    bool load=resume;
    for(int k=0;k<M;k++)load&=filesystem::exists(model.file(i+k));
    Solver<M> s(model,i,graph);
    s.init(load);
    if(!load)s.solve();
    s.publish(load);
}
}
int main(int argc,char**argv) try{
    if(argc<2)throw invalid_argument("chapters directory [resume] [stop=firstId]");
    Spec model(argv[1]);
    bool resume=false;
    int stop=model.count;
    for(int j=2;j<argc;j++){
        string arg=argv[j];
        if(arg=="resume")resume=true;
        else if(arg.starts_with("stop="))stop=stoi(arg.substr(5));
        else throw invalid_argument("flag");
    }
    // A new run invalidates all old suffixes even if their files remain.
    // An interrupted two-orientation write is replayed as a unit.
    auto text=[](Path path){
        ifstream f(path,ios::binary);
        return string(istreambuf_iterator<char>(f),istreambuf_iterator<char>());
    };
    const string version="DSCH2-early-offer\n"+text(model.dir/"plan");
    Path cursor=model.dir/"cursor",temp=model.dir/"cursor.tmp";
    int previous=0;
    if(resume){
        ifstream f(cursor,ios::binary);
        if(!(f>>previous)||f.get()!='\n'||previous<0||previous>model.count||
           string(istreambuf_iterator<char>(f),istreambuf_iterator<char>())!=version||
           (previous&&model.laws[previous].opp>previous))
            throw runtime_error("resume cursor or plan");
        for(int t=1;t<=previous;t++)if(!filesystem::exists(model.file(t)))
            throw runtime_error("missing checkpoint table");
    }
    auto progress=[&](int t){
        ofstream f(temp,ios::binary);
        f<<t<<'\n'<<version;
        f.close();
        if(!f)throw runtime_error("checkpoint");
        filesystem::rename(temp,cursor);
    };
    if(!resume)progress(0);
    BoardSet graph(model.n);
    cerr<<"boards="<<graph.nodes<<" words="<<graph.words<<" orientations="<<model.count<<"\n";
    for(int i=1;i<=min(stop,model.count);i=model.laws[i].opp+1){
        if(model.laws[i].opp==i)run<1>(model,i,graph,i<=previous);
        else run<2>(model,i,graph,i<=previous);
        if(i>previous)progress(model.laws[i].opp);
    }
}catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
