// A one-sided strategy fixes *only* the designated player's choices.
// Bound expected final stake even against arbitrary opponent policies.
// Multiplicative scale is the stake at the start of the current turn.
#include "contact_graph.hpp"
namespace {
constexpr int S=1<<28;
using Val=array<int32_t,8>;
// First bit: roller owns. Second (low) bit: roller follows policy.
using Bound=array<int32_t,4>;
constexpr int unit=16;
constexpr int limit=1000000000;
struct Strategy {
    int id;
    bool offer,accept;
    // Offset in the child list of the prescribed checker play for each
    // of the two possible owners. Ties go to the lowest opponent ID.
    uint8_t action[21][2];
};
struct Block : Moves {
    vector<Strategy> policy;
    void fix(const vector<Val>& v) {
        auto p=packed.data();
        for(int id:states) {
            Strategy st{id,false,2LL*v[id][1]<=S,{}};
            int64_t roll=0;
            for(int r=0;r<21;r++) {
                int m=*p>>24;
                for(int u=0;u<=1;u++) {
                    int col=u?1:3;
                    int lowest=v[*p&mask][col];
                    for(int k=1;k<m;k++) {
                        int x=v[p[k]][col];
                        if(x<lowest) {lowest=x;st.action[r][u]=k;}
                    }
                    if(u==1) roll-=int64_t(weights[r])*lowest;
                }
                p+=m;
            }
            st.offer=36*min<int64_t>(S,2LL*v[id][0])>roll;
            policy.push_back(st);
        }
    }
    int run(const Bound *old,Bound *next,bool both,int &peak) const {
        int maxIncrease=0;
        const auto *p=packed.data();
        for(const auto &s:policy) {
            int64_t total[4]{};
            for(int r=0;r<21;r++) {
                int m=*p>>24,w=weights[r];
                // successor under a roll with "theirs": next roller owns
                int c0=p[s.action[r][0]]&mask, c1=p[s.action[r][1]]&mask;
                int x=old[c0][3],y=old[c1][1];
                if(!both) {
                    x=old[*p&mask][3];y=old[*p&mask][1];
                    for(int j=1;j<m;j++) {
                        const auto &a=old[p[j]];
                        x=max(x,a[3]);y=max(y,a[1]);
                    }
                }
                total[0]+=int64_t(w)*x;
                total[1]+=int64_t(w)*old[c0][2];
                total[2]+=int64_t(w)*y;
                total[3]+=int64_t(w)*old[c1][0];
                p+=m;
            }
            if(!both || s.offer) {
                auto doubling=s.accept?2*total[0]:36LL*unit;
                total[2]=both?doubling:max<int64_t>(total[2],doubling);
            }
            if(s.offer) total[3]=both?(s.accept?2*total[1]:36LL*unit):
                max<int64_t>(36LL*unit,2*total[1]);
            for(int j=0;j<4;j++) {
                int z=int((total[j]+35)/36);
                maxIncrease=max(maxIncrease,z-old[s.id][j]);
                peak=max(peak,z);
                next[s.id][j]=min(limit,z+unit);
            }
        }
        return maxIncrease;
    }
};
} // namespace
int main(int argc,char **argv) try {
    if(argc<5 || argc>6) throw invalid_argument("stake N input output steps [pair]");
    bool both=argc==6 && string(argv[5])=="pair";
    Boards g(stoi(argv[1]));
    int rounds=stoi(argv[4]);
    auto start=chrono::steady_clock::now();
    vector<Val> v(g.N*g.N);
    ifstream f(argv[2],ios::binary);
    if(!f.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(Val)) || f.peek()!=EOF)
        throw runtime_error("input");
    vector<Bound> h(v.size(),Bound{unit,unit,unit,unit}),b=h;
    vector<Block> gph(g.N);
    #pragma omp parallel for schedule(dynamic)
    for(int i=1;i<g.N;i++) {
        gph[i].build(g,i);
        gph[i].fix(v);
    }
    for(int k=1;k<=rounds;k++) {
        int peak=0,res=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:peak,res)
        for(int i=1;i<g.N;i++) res=max(res,gph[i].run(h.data(),b.data(),both,peak));
        cerr<<"k="<<k<<" peak="<<peak<<" excess="<<res<<" time="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
        if(!res) {
            ofstream out(argv[3],ios::binary);
            out.write(reinterpret_cast<char*>(h.data()),h.size()*sizeof(Bound));
            out.close();
            if(!out) throw runtime_error("write");
            return 0;
        }
        if(peak>=limit-unit) break;
        h.swap(b);
    }
    throw runtime_error("no stake bound found within budget");
} catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
