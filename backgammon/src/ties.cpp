// Identify cubeless decisions for which even the least opposing upper
// endpoint is not certified by a strict or weak separation of intervals.
#include "contact_graph.hpp"
namespace {
using I=int64_t;
struct Box{I l,u;};
struct Tally {
    I positions=0,alternative=0,ambiguous=0,noncontact=0,comparisons=0;
    vector<pair<uint32_t,uint32_t>> pairs;
};
}
int main(int argc,char** argv) try {
    if(argc!=4)throw invalid_argument("ties N cubeless.bin pairs.bin");
    Boards g(stoi(argv[1]));
    vector<Box> db(g.N*g.N);
    ifstream f(argv[2],ios::binary);
    if(!f.read((char*)db.data(),db.size()*sizeof(Box)) || f.peek()!=EOF)throw invalid_argument("size");
    vector<Tally> count(g.N);
    auto race=[&](int id){return id<3 || g.side[id%g.N][2]+g.side[id/g.N][2]<=24;};
    #pragma omp parallel for schedule(dynamic)
    for(int a=1;a<g.N;a++) {
        auto &t=count[a];
        Generator generator(g);
        vector<uint32_t> edges;
        for(int b=1;b<g.N;b++) if(g.valid(a,b)) {
            t.positions++;
            edges.clear();
            generator.emit(a,b,edges);
            for(auto p=edges.begin();p!=edges.end();) {
                int size=*p>>24;
                *p&=mask;
                auto end=p+size;
                if(size>1) {
                    t.alternative++;
                    auto best=*min_element(p,end,[&](int i,int j){return db[i].u<db[j].u;});
                    bool undecided=false,races=race(best);
                    for(auto q=p;q!=end;q++) if(*q!=best && db[*q].l<db[best].u) {
                        t.comparisons++;
                        undecided=true;
                        races&=race(*q);
                        t.pairs.emplace_back(min(best,*q),max(best,*q));
                    }
                    if(undecided){ t.ambiguous++;t.noncontact+=races; }
                }
                p=end;
            }
        }
    }
    Tally total;
    for(auto &t:count) {
        total.positions+=t.positions;total.alternative+=t.alternative;total.ambiguous+=t.ambiguous;
        total.noncontact+=t.noncontact;total.comparisons+=t.comparisons;
        total.pairs.insert(total.pairs.end(),t.pairs.begin(),t.pairs.end());
    }
    auto &v=total.pairs;
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
    ofstream out(argv[3],ios::binary);
    int contact=0;
    for(auto [a,b]:v) {
        out.write((char*)&a,4);out.write((char*)&b,4);
        contact+=!race(a)||!race(b);
    }
    out.close();
    if(!out)throw runtime_error("write");
    cout<<"boards="<<total.positions<<" multipleChoices="<<total.alternative
        <<" ambiguous="<<total.ambiguous<<" races="<<total.noncontact
        <<" comparisons="<<total.comparisons<<" distinctPairs="<<v.size()
        <<" contactPairs="<<contact<<"\n";
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
