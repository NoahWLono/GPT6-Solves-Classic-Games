// Exact equalities for difficult decisions. Only visit dependencies still
// competitive inside an independently verified contact interval certificate.
#include "contact_graph.hpp"
#include "wide.hpp"
#include <unordered_map>
namespace {
using I=int64_t;
constexpr I grid=I(1)<<56;
struct Box{I l,u;};
struct Proof {
    Boards g;
    vector<Box> db;
    vector<int8_t> status;
    Number tick{{1}},six;
    unordered_map<int,Number> value;
    unsigned maxDepth=0;
    Proof(int n,const char *path):g(n),db(g.N*g.N),status(g.N*g.N) {
        ifstream f(path,ios::binary);
        if(!f.read((char*)db.data(),db.size()*sizeof(Box)) || f.peek()!=EOF)throw invalid_argument("size");
        for(auto [l,u]:db) if(l< -3*grid || u>3*grid || u<l)throw invalid_argument("box");
        for(int i=0;i<80;i++) tick.add(tick,i<28?8:35);
        six=convert(3*grid);
    }
    Number convert(I score) const {return Number{}.add(tick,score+3*grid);}
    bool visit(int id,Number &x,unsigned depth=0) {
        if(db[id].l==db[id].u) { x=convert(db[id].l);return true; }
        if(status[id]==1){x=value.at(id);return true;}
        if(status[id] || depth>=80)return false;
        maxDepth=max(maxDepth,depth);
        int a=id/g.N,b=id%g.N;
        if(!g.valid(a,b))throw invalid_argument("non-live position");
        status[id]=-1;
        Generator gen(g);
        vector<uint32_t> edges;
        gen.emit(a,b,edges);
        Number sum;
        auto p=edges.begin();
        for(int weight:weights) {
            auto end=p+(*p>>24);
            *p&=mask;
            auto best=min_element(p,end,[&](auto i,auto j){return db[i].u<db[j].u;});
            Number z;
            if(!visit(*best,z,depth+1))return false;
            for(auto q=p;q!=end;++q)if(q!=best && db[*q].l<db[*best].u) {
                if(!(convert(db[*q].l)<z))continue;
                Number y;
                if(!visit(*q,y,depth+1))return false;
                if(y<z)z=y;
            }
            sum.add(z,weight);
            p=end;
        }
        x=six.minus(sum.avg());
        if(x<convert(db[id].l)||convert(db[id].u)<x)throw logic_error("violated source box");
        status[id]=1;
        value[id]=x;
        return true;
    }
};
}
int main(int argc,char** argv) try {
    if(argc!=5)throw invalid_argument("lift N cubeless.bin pairs.bin output.txt");
    Proof p(stoi(argv[1]),argv[2]);
    ifstream pairs(argv[3],ios::binary);
    if(!pairs)throw invalid_argument("pair file");
    uint32_t a,b;
    int total=0,unproved=0,strict=0;
    while(pairs.read((char*)&a,4)){
        if(!pairs.read((char*)&b,4) || a>=p.db.size()||b>=p.db.size())throw invalid_argument("pair");
        Number x,y;
        bool ok=p.visit(a,x);
        ok=p.visit(b,y)&&ok;
        if(ok)strict+=(x!=y);
        else if(++unproved<=20)cerr<<"unresolved "<<a<<" "<<b<<"\n";
        total++;
    }
    ofstream out(argv[4]);
    for(size_t i=0;i<p.status.size();i++)if(p.status[i]==1)
        out<<i<<" "<<p.value.at(i).hex()<<"\n";
    out.close();if(!out)throw runtime_error("output");
    cout<<"comparisons="<<total<<" strict="<<strict<<" uncertified="<<unproved
        <<" exactRows="<<p.value.size()<<" maxDFS="<<p.maxDepth<<"\n";
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
