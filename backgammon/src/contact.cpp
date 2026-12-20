// Cubeless N-checker contact solver. Generate all legal turns once and iterate
// a pair of outward-rounded bounds synchronously. IDs are relative to roller.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr int64_t S=int64_t{1}<<56;
constexpr uint32_t mask=(1<<24)-1;
struct Range {int64_t lo,hi;};
static_assert(sizeof(Range)==16 && endian::native==endian::little);
using Side=array<int,3>; // increasing distances, left-padded with off
struct Move {int to, enemy;}; // enemy point in enemy coordinates or zero
int key(Side a){return (a[2]*26+a[1])*26+a[0];}
struct Boards {
    int n,N;
    vector<Side> side;
    array<int,26*26*26> id{};
    vector<array<vector<Move>,7>> step;
    vector<array<int,25>> hit;
    explicit Boards(int count):n(count) {
        if(n<1 || n>3) throw invalid_argument("N in 1..3");
        for(int k=0;k<=25;++k) for(int j=0;j<=(n>=2?k:0);++j)
            for(int i=0;i<=(n==3?j:0);++i) {
                Side x{i,j,k}; id[key(x)]=side.size(); side.push_back(x);
            }
        N=side.size();
        step.resize(N);
        hit.resize(N);
        for(int a=0;a<N;++a) {
            auto x=side[a];
            for(int q=0;q<25;++q) {
                int t=q?std::count(x.begin(),x.end(),q):0;
                auto y=x;
                if(t==1) {*find(y.begin(),y.end(),q)=25;sort(y.begin(),y.end());}
                hit[a][q]=t>1?-1:id[key(y)];
            }
            for(int d=1;d<=6;++d) for(int i=0;i<3;++i) {
                int p=x[i];
                if (!p || (i && p==x[i-1]) || (x[2]==25 && p!=25)) continue;
                int q=max(p-d,0);
                if(!q && (x[2]>6 || (p<d && x[2]>p))) continue;
                auto y=x; y[i]=q; sort(y.begin(),y.end());
                step[a][d].push_back({id[key(y)],q?25-q:0});
            }
        }
    }
    bool valid(int a,int b) const {
        if(!a||!b) return false;
        for(int p:side[a]) for(int q:side[b]) if(p&&q&&p+q==25) return false;
        return true;
    }
    // Terminal IDs 0,1,2 encode opponent losses of 1,2,3 respectively.
    uint32_t target(int a,int b) const {
        return a?b*N+a : side[b][3-n]==0?0:side[b][2]>=19?2:1;
    }
};

struct Generator {
    const Boards &g;
    int top;
    vector<uint32_t> legal;
    explicit Generator(const Boards &g):g(g){}
    void extend(int a,int b,int d,int e,int left,int score) {
        if(left) {
            bool moved=false;
            for(auto m:g.step[a][d]) {
                int opp=g.hit[b][m.enemy];
                if(opp<0) continue;
                moved=true;
                extend(m.to,opp,e,e,left-1,score+8+d);
            }
            if(moved) return;
        }
        if(score<top) return;
        if(score>top) {top=score;legal.clear();}
        legal.push_back(g.target(a,b));
    }
    // Score = 8*length + die sum, strictly prioritizing length for
    // the two orders of one fixed non-double and for any double.
    void emit(int a,int b,vector<uint32_t>& out) {
        for(int d=1;d<=6;++d) for(int e=d;e<=6;++e) {
            top=-1;
            extend(a,b,d,e,d==e?4:2,0);
            if(e!=d) extend(a,b,e,d,2,0);
            sort(legal.begin(),legal.end());
            legal.erase(unique(legal.begin(),legal.end()),legal.end());
            if(legal.empty() || legal.size()>255) throw logic_error("branch count");
            size_t base=out.size();
            out.insert(out.end(),legal.begin(),legal.end());
            out[base]|=uint32_t(legal.size())<<24;
        }
    }
};

constexpr array<int,21> weights={1,2,2,2,2,2,1,2,2,2,2,1,2,2,2,1,2,2,1,2,1};
struct Slice {
    vector<int> states;
    vector<uint32_t> packed;
    void build(const Boards &g,int a) {
        Generator gen(g);
        for(int b=1;b<g.N;++b) if(g.valid(a,b)) {
            states.push_back(a*g.N+b);
            gen.emit(a,b,packed);
        }
        packed.shrink_to_fit();
    }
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
    if(argc<4 || argc>5) throw invalid_argument("contact N file iterations [resume]");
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
    for(int i=0;i<3;++i) v[i]={-(i+1)*S,-(i+1)*S};
    for(auto &slice:graph) for(int id:slice.states) v[id]={-3*S,3*S};
    if(argc==5) {
        if(string(argv[4])!="resume") throw invalid_argument("resume");
        ifstream in(file,ios::binary);
        if(!in.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(Range)) || in.peek()!=EOF)
            throw runtime_error("checkpoint length");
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
