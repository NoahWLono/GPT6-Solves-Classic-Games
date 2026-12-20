// Linear dependencies of a certified cubeless policy, with no recursion.
// Reverse topological component order is the order of exact evaluation.
#include "contact_graph.hpp"
#include <map>
#include <numeric>
#include <tuple>
struct Value { int64_t lo,hi; };
struct Block {
    int vertices=0,bars=0;
    int64_t edges=0;
    int id=0;
};
int main(int argc,char**argv)try{
    if(argc<3||argc>4)throw invalid_argument("structure n table [policy.bin]");
    static_assert(endian::native==endian::little);
    Boards g(stoi(argv[1]));
    const int N=g.N,size=N*N;
    vector<Value> v(size);
    ifstream in(argv[2],ios::binary);
    if(!in.read((char*)v.data(),16LL*size)||in.peek()!=EOF)throw invalid_argument("size");
    for(auto b:v)if(b.lo>b.hi||b.lo< -(3LL<<56)||b.hi>(3LL<<56))
        throw invalid_argument("range");
    ofstream save;
    if(argc==4){save.open(argv[3],ios::binary);if(!save)throw invalid_argument("open");}
    vector<int> first(size+1),rev(size+1);
    vector<uint32_t> edges,work;
    edges.reserve((g.n==3?7953353:g.n==2?106552:601)*21);
    int valid=0;
    Generator gen(g);
    vector<uint8_t> seen(size);
    for(int i=0;i<size;i++){
        first[i]=edges.size();
        int a=i/N,b=i%N;
        if(!g.valid(a,b)){seen[i]=2;continue;}
        valid++;
        work.clear();
        gen.emit(a,b,work);
        uint32_t rec[22];rec[0]=i;
        auto p=work.data();
        for(int k=1;k<=21;k++){
            auto end=p+(*p>>24);
            uint32_t best=*p++&mask;
            while(p<end){
                uint32_t q=*p++;
                if(pair(v[q].hi,q)<pair(v[best].hi,best))best=q;
            }
            rec[k]=best;
            if(best>2){edges.push_back(best);rev[best]++;}
        }
        if(argc==4)save.write((char*)rec,sizeof(rec));
    }
    if(argc==4){save.close();if(!save)throw runtime_error("save");}
    v.clear();v.shrink_to_fit();
    first[size]=edges.size();
    partial_sum(rev.begin(),rev.end(),rev.begin());
    vector<uint32_t> back(edges.size());
    for(int i=0;i<size;i++)for(int p=first[i];p<first[i+1];p++)back[--rev[edges[p]]]=i;
    vector<int> order;order.reserve(valid);
    vector<pair<int,int>> dfs;
    for(int i=0;i<size;i++)if(!seen[i]){
        dfs.emplace_back(i,first[i]);
        seen[i]=1;
        while(!dfs.empty()){
            auto &[s,k]=dfs.back();
            if(k==first[s+1]){order.push_back(s);dfs.pop_back();continue;}
            int u=edges[k++];
            if(!seen[u]){dfs.emplace_back(u,first[u]);seen[u]=1;}
        }
    }
    if(int(order.size())!=valid)throw logic_error("order");
    // The largest remaining finish time belongs to a source SCC.
    // The second DFS traverses incoming edges.
    vector<int> group(size,-1),stack;
    vector<Block> blocks;
    for(auto p=order.rbegin();p!=order.rend();p++)if(group[*p]<0){
        int id=blocks.size();
        stack.push_back(*p);group[*p]=id;
        Block z;z.id=id;
        while(!stack.empty()){
            int s=stack.back();stack.pop_back();
            z.vertices++;
            z.bars+=g.side[s/N][2]==25;
            for(int j=rev[s];j<rev[s+1];j++){
                int u=back[j];
                if(group[u]<0){group[u]=id;stack.push_back(u);}
            }
        }
        blocks.push_back(z);
    }
    int dances=0;
    for(int i=0;i<size;i++)for(int j=first[i];j<first[i+1];j++){
        int b=group[edges[j]],a=group[i];
        if(b<a||a<0)throw logic_error("not topological");
        if(b==a)blocks[b].edges++;
        if(g.side[edges[j]/N][2]!=25){
            auto pips=[&](int s){auto x=g.side[s/N],y=g.side[s%N];
                return accumulate(x.begin(),x.end(),0)+accumulate(y.begin(),y.end(),0);};
            if(pips(i)<=pips(edges[j])){
                if(int(edges[j])!=(i%N)*N+i/N)throw logic_error("unexpected no-progress edge");
                dances++;
            }
        }
    }
    sort(blocks.begin(),blocks.end(),[](const Block&a,const Block&b){
        return pair(a.vertices,a.id)>pair(b.vertices,b.id);});
    int cyclic=0,active=0,bar=0;
    int64_t total=0;
    for(auto &z:blocks)if(z.edges){
        cyclic++;active+=z.vertices;bar+=z.bars;total+=z.edges;
    }
    cout<<"live="<<valid<<" nonterminalEdges="<<edges.size()<<" components="<<blocks.size()
        <<" cyclic="<<cyclic<<" cyclicNodes="<<active<<" cyclicEdges="<<total<<" nonBarDances="<<dances<<" barVariables="<<bar<<"\n";
    int n=0;
    for(auto &z:blocks)if(z.edges&&n++<20)
        cout<<"component="<<z.id<<" live="<<z.vertices<<" edges="<<z.edges<<" rollerBar="<<z.bars<<"\n";
}catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
