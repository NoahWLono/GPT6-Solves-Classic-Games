// Qualitative counter to stake escape: force a positive chance of winning
// at every state with a positive lower security claim for the designated player.
#include "contact_graph.hpp"
namespace {
using Scores=array<int32_t,8>;
using Ranks=array<uint8_t,4>;
constexpr int S=1<<28;
struct Proof : Moves {
    int step(const vector<Scores> &v,const vector<Ranks> &h,vector<Ranks> &b,int k,
             int &missing) const {
        int gained=0;
        auto p=packed.data();
        for(int id:states) {
            auto &out=b[id];
            out=h[id];
            int64_t roll=0;
            bool can[4]{};
            for(int r=0;r<21;r++) {
                int m=(*p>>24);
                int best0=*p&mask,best1=best0;
                bool a0=true,a1=true;
                for(int j=0;j<m;j++) {
                    int c=p[j]&mask;
                    if(v[c][3]<v[best0][3]) best0=c;
                    if(v[c][1]<v[best1][1]) best1=c;
                    a0&=c>=3 && h[c][3];
                    a1&=c>=3 && h[c][1];
                }
                can[0]|=a0;
                can[1]|=best0<3 || h[best0][2];
                can[2]|=a1;
                can[3]|=best1<3 || h[best1][0];
                roll-=int64_t(weights[r])*v[best1][1];
                p+=m;
            }
            bool offer=36*min<int64_t>(S,2LL*v[id][0])>roll;
            bool accept=2LL*v[id][1]<=S;
            can[2]=can[2] && accept && can[0];
            if(offer) can[3]=can[1];
            for(int j=0;j<4;++j) {
                if(can[j] && !out[j]) {out[j]=k; ++gained;}
                bool need=(j%2==1)?(v[id][j-1]>0):(v[id][j+1]<0);
                missing+=need && !out[j];
            }
        }
        return gained;
    }
};
}
int main(int argc,char **argv) try {
    if(argc!=4) throw invalid_argument("wins N input output");
    Boards g(stoi(argv[1]));
    vector<Scores> v(g.N*g.N);
    ifstream f(argv[2],ios::binary);
    if(!f.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(Scores)) || f.peek()!=EOF)
        throw runtime_error("input");
    vector<Ranks> h(v.size()),b=h;
    vector<Proof> graph(g.N);
    #pragma omp parallel for schedule(dynamic)
    for(int i=1;i<g.N;i++) graph[i].build(g,i);
    for(int k=1;k<256;k++) {
        int missing=0,gained=0;
        #pragma omp parallel for schedule(dynamic,4) reduction(+:missing,gained)
        for(int i=1;i<g.N;i++) gained+=graph[i].step(v,h,b,k,missing);
        cerr<<"k="<<k<<" new="<<gained<<" uncovered="<<missing<<"\n";
        h.swap(b);
        if(!missing) {
            ofstream out(argv[3],ios::binary);
            out.write(reinterpret_cast<char*>(h.data()),h.size()*sizeof(Ranks));
            out.close();
            if(!out) throw runtime_error("write");
            return 0;
        }
        if(!gained) break;
    }
    throw runtime_error("no rank proof");
} catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
