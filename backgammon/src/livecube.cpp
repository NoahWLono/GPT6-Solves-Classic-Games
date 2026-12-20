// Stake-normalized equations. Four fields in a cache-aligned vector.
// This is only a Bellman experiment until the tail condition is checked.
#include "contact_graph.hpp"
namespace {
constexpr int S=1<<28;
struct alignas(32) Row {
    int32_t x[8]; // lo,hi per field: theirs, ours, center, Jacoby center
    bool operator==(const Row &) const = default;
};
static_assert(sizeof(Row)==32 && endian::native==endian::little);
int down(int64_t z){return int((z-(z<0?35:0))/36);}

struct Step : Moves {
    int run(const Row *old,Row *now) const {
        auto ptr=packed.data();
        int worst=0;
        for(int id:states) {
            int64_t sum[8]{};
            for(int weight:weights) {
                auto end=ptr+(*ptr>>24);
                Row v=old[(*ptr++)&mask];
                while(ptr!=end) {
                    const auto &r=old[*ptr++];
                    #pragma omp simd
                    for(int j=0;j<8;++j) v.x[j]=min(v.x[j],r.x[j]);
                }
                #pragma omp simd
                for(int j=0;j<8;++j) sum[j]+=int64_t(v.x[j])*weight;
            }
            Row w;
            for(int i=0;i<8;i+=2) {
                int j=i<4?i^2:i;
                w.x[i]=down(-sum[j+1]);
                w.x[i+1]=-down(sum[j]);
            }
            for(int k=2;k<8;++k) w.x[k]=max(w.x[k],min(S,2*w.x[k&1]));
            for(int k=0;k<8;k+=2) {
                w.x[k]=max(w.x[k],old[id].x[k]);
                w.x[k+1]=min(w.x[k+1],old[id].x[k+1]);
                if(w.x[k]>w.x[k+1]) throw logic_error("inverted interval");
                worst=max(worst,w.x[k+1]-w.x[k]);
            }
            now[id]=w;
        }
        return worst;
    }
};
void save(const string &path,const vector<Row> &v) {
    ofstream f(path+".tmp",ios::binary);
    f.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(Row));
    f.close();
    if(!f || rename((path+".tmp").c_str(),path.c_str())) throw runtime_error("write");
}
}
int main(int argc,char **argv) try {
    if(argc<4 || argc>6) throw invalid_argument("livecube N file steps [single] [resume]");
    bool single=false,resume=false;
    for(int i=4;i<argc;i++) {
        if(string(argv[i])=="single") single=true;
        else if(string(argv[i])=="resume") resume=true;
        else throw invalid_argument("unknown option");
    }
    Boards g(stoi(argv[1]));
    string filename=argv[2];
    int count=stoi(argv[3]);
    auto start=chrono::steady_clock::now();
    vector<Step> graph(g.N);
    #pragma omp parallel for schedule(dynamic)
    for(int a=1;a<g.N;a++) graph[a].build(g,a);
    vector<Row> v(g.N*g.N);
    for(int i=0;i<3;i++) for(int j=0;j<8;j++) v[i].x[j]=single||j>=6?-S:-(i+1)*S;
    for(const auto& moves:graph) for(int id:moves.states)
        for(int j=0;j<8;j++) v[id].x[j]=(j%2?3:-3)*S;
    if(resume) {
        ifstream f(filename,ios::binary);
        if(!f.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(Row))||f.peek()!=EOF)
            throw runtime_error("checkpoint");
        for(auto &r:v) for(auto x:r.x) if(x< -3*S || x>3*S) throw runtime_error("range");
        for(int i=0;i<3;i++) for(int j=0;j<8;j++)
            if(v[i].x[j]!=(single||j>=6?-S:-(i+1)*S))
                throw runtime_error("checkpoint has different scoring rules");
    }
    auto other=v;
    for(int i=1;i<=count;i++) {
        int worst=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:worst)
        for(int a=1;a<g.N;a++) worst=max(worst,graph[a].run(v.data(),other.data()));
        v.swap(other);
        if(i%25==0 || i==count || worst<=128) save(filename,v);
        cerr<<"step="<<i<<" width="<<worst<<"/"<<S<<" elapsed="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
        if(worst<=128) break;
    }
} catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
