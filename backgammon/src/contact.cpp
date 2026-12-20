// Cubeless N-checker contact solver. Generate all legal turns once and iterate
// a pair of outward-rounded bounds synchronously. IDs are relative to roller.
#include "contact_graph.hpp"

namespace {
constexpr int64_t S=int64_t{1}<<56;
struct Range {int64_t lo,hi;};
static_assert(sizeof(Range)==16 && endian::native==endian::little);
struct Slice : Moves {
    static int64_t down(int64_t z) {return (z-(z<0?35:0))/36;}
    uint64_t sweep(const Range *old,Range *next) const {
        auto p=packed.data();
        uint64_t gap=0;
        for(int id:states) {
            int64_t l=0,h=0;
            for(int weight:weights) {
                const uint32_t *end=p+(*p>>24);
                Range r=old[(*p++)&mask];
                while(p!=end) {
                    Range t=old[*p++];
                    r.lo=min(r.lo,t.lo); r.hi=min(r.hi,t.hi);
                }
                l+=weight*r.lo; h+=weight*r.hi;
            }
            Range v{down(-h),-down(l)};
            // Keep an existing valid barrier if directed rounding stalls.
            v.lo=max(v.lo,old[id].lo);
            v.hi=min(v.hi,old[id].hi);
            next[id]=v;
            gap=max(gap,uint64_t(v.hi-v.lo));
        }
        return gap;
    }
};

void save(const string &file,const vector<Range>& v) {
    ofstream out(file+".tmp",ios::binary);
    out.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(Range));
    out.close();
    if(!out || rename((file+".tmp").c_str(),file.c_str())) throw runtime_error("save");
}
} // namespace

int main(int argc,char **argv) try {
    if(argc<4 || argc>6) throw invalid_argument("contact N file iterations [single] [resume]");
    bool single=argc>4 && string(argv[4])=="single";
    bool resume=argc>4 && string(argv[argc-1])=="resume";
    if(argc!=4+int(single)+int(resume)) throw invalid_argument("flags");
    Boards g(stoi(argv[1]));
    string file=argv[2];
    int rounds=stoi(argv[3]);
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    vector<Slice> graph(g.N);
    uint64_t live=0,edges=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:live,edges)
    for(int a=1;a<g.N;++a) {
        graph[a].build(g,a);
        live+=graph[a].states.size();
        edges+=graph[a].packed.size();
    }
    cerr<<"sides="<<g.N<<" live="<<live<<" edges="<<edges<<" build="<<elapsed()<<"\n";
    vector<Range> v(g.N*g.N);
    for(int i=0;i<3;++i) v[i]={-(single?1:i+1)*S,-(single?1:i+1)*S};
    for(auto &slice:graph) for(int id:slice.states) v[id]={-3*S,3*S};
    if(resume) {
        ifstream in(file,ios::binary);
        if(!in.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(Range)) || in.peek()!=EOF)
            throw runtime_error("checkpoint length");
        for(int i=0;i<3;i++) if(v[i].lo!=-(single?1:i+1)*S || v[i].lo!=v[i].hi)
            throw runtime_error("checkpoint mode");
        for(auto x:v) if(x.lo< -3*S || x.hi>3*S || x.lo>x.hi) throw runtime_error("checkpoint range");
    }
    auto next=v;
    uint64_t gap=0;
    for(int k=1;k<=rounds;++k) {
        gap=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:gap)
        for(int a=1;a<g.N;++a) gap=max(gap,graph[a].sweep(v.data(),next.data()));
        v.swap(next);
        if(k%10==0 || k==rounds || gap<=128) save(file,v);
        cerr<<"sweep="<<k<<" maxWidth="<<gap<<"/"<<S<<" elapsed="<<elapsed()<<"\n";
        if(gap<=128) break;
    }
    return 0;
} catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
