// Find a strict weighted contraction for the normalized equations on a
// supplied finite-horizon box. Work on owned states only. The center
// equations with fixed owned values are ordinary stopping games.
#include "contact_graph.hpp"
namespace {
constexpr int S=1<<28;
using Interval=array<int32_t,8>;
using Weight=array<uint16_t,2>;
using I=int64_t;
struct Row {
    int id;
    bool roll,take;
};
struct Part {
    vector<Row> nodes;
    vector<uint32_t> edges;
    void build(const Boards &g,int a,const vector<Interval> &db,int margin) {
        Generator gen(g);
        vector<uint32_t> plays;
        for(int b=1;b<g.N;++b) if(g.valid(a,b)){
            plays.clear();
            gen.emit(a,b,plays);
            const uint32_t *p=plays.data();
            I L[2]{},U[2]{};
            for(int w:weights) {
                int m=*p>>24;
                for(int k=0;k<2;k++){
                    int field=2*(1-k),hi=INT32_MAX,lo=INT32_MAX;
                    for(int j=0;j<m;j++) {
                        const auto &x=db[p[j]&mask];
                        lo=min(lo,x[field]);
                        hi=min(hi,x[field+1]);
                    }
                    L[k]-=I(w)*hi;
                    U[k]-=I(w)*lo;
                    // A child with lower endpoint above min U cannot win.
                    auto h=edges.size();
                    for(int j=0;j<m;j++) {
                        int id=p[j]&mask;
                        if(db[id][field]<=hi+margin) edges.push_back(id);
                    }
                    if(h==edges.size())throw logic_error("empty candidate");
                    edges[h]|=uint32_t(edges.size()-h)<<24;
                }
                p+=m;
            }
            bool roll=U[1]+36LL*margin>=min<I>(I(S)*36,2*L[0]);
            bool take=2*L[0]<=I(S+margin)*36 && min<I>(I(S)*36,2*U[0])+36LL*margin>=L[1];
            nodes.push_back({a*g.N+b,roll,take});
        }
        edges.shrink_to_fit();
    }
    int sweep(const Weight *w,Weight *out,int &peak) const {
        auto p=edges.data();
        int change=0;
        for(auto s:nodes){
            int a=0,b=0;
            for(int f:weights){
                auto end=p+(*p>>24);
                int x=w[(*p++)&mask][1];
                while(p<end) x=max(x,int(w[*p++][1]));
                a+=f*x;
                end=p+(*p>>24);
                int y=w[(*p++)&mask][0];
                while(p<end) y=max(y,int(w[*p++][0]));
                b+=f*y;
            }
            int ans[2]={a,max(s.roll?b:0,s.take?2*a:0)};
            for(int k=0;k<2;++k){
                int t=1+(ans[k]+35)/36;
                change=max(change,t-int(w[s.id][k]));
                peak=max(peak,t);
                out[s.id][k]=uint16_t(min(65535,t));
            }
        }
        return change;
    }
};
}
int main(int argc,char **argv) try {
    if(argc<5||argc>6)throw invalid_argument("weights N bracket output maxSteps [margin]");
    int margin=argc==6?stoi(argv[5]):0;
    if(margin<0||margin>S)throw invalid_argument("margin");
    static_assert(endian::native==endian::little);
    auto start=chrono::steady_clock::now();
    Boards g(stoi(argv[1]));
    int steps=stoi(argv[4]);
    vector<Interval> db(g.N*g.N);
    ifstream in(argv[2],ios::binary);
    if(!in.read((char*)db.data(),db.size()*sizeof(Interval)) || in.peek()!=EOF)
        throw invalid_argument("input");
    vector<Part> graph(g.N);
    size_t entries=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:entries)
    for(int a=1;a<g.N;a++){
        graph[a].build(g,a,db,margin);
        entries+=graph[a].edges.size();
    }
    cerr<<"retained="<<entries<<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    vector<Weight> w(db.size()),out(db.size());
    db.clear();
    db.shrink_to_fit();
    for(int i=1;i<=steps;++i){
        int delta=0,largest=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:delta,largest)
        for(int a=1;a<g.N;++a)delta=max(delta,graph[a].sweep(w.data(),out.data(),largest));
        if(i==1||i%5==0||!delta||largest>65535)
            cerr<<"iteration="<<i<<" max="<<largest<<" increment="<<delta
                <<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        if(largest>65535) throw runtime_error("weight overflow");
        if(!delta) {
            ofstream file(argv[3],ios::binary);
            file.write((char*)w.data(),w.size()*sizeof(Weight));
            file.close();
            if(!file) throw runtime_error("write");
            return 0;
        }
        w.swap(out);
    }
    throw runtime_error("step budget");
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
