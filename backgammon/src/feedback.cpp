// Greedy feedback vertex set. A proposed solution never depends on the
// quality of this heuristic. The decoder checks the order and all equations.
#include <array>
#include <vector>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <numeric>
#include <cstring>
#include <tuple>
#include <cstdint>
#include <bit>
using namespace std;
namespace{
constexpr int n=351*351;
using Record=array<uint32_t,22>;
struct Graph {
    vector<vector<int>> out,in;
    vector<int> ids,steps;
    vector<char> live;
    Graph(const char* path):out(n),in(n),steps(n),live(n) {
        int a=0,pips[351];
        for(int i=0;i<=25;i++)for(int j=0;j<=i;j++)pips[a++]=i+j;
        ifstream f(path,ios::binary);
        if(!f)throw runtime_error("input");
        while(f.peek()!=EOF){
            Record row;
            if(!f.read((char*)&row,sizeof(row)))throw logic_error("record");
            int i=row[0];if(i<3||i>=n||live[i])throw logic_error("id");
            live[i]=1;ids.push_back(i);steps[i]=pips[i%351]+pips[i/351];
            for(int j=1;j<=21;j++){
                if(row[j]>=n)throw logic_error("target");
                if(row[j]>=3)out[i].push_back(row[j]);
            }
            auto &v=out[i];
            sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
            for(int t:v)in[t].push_back(i);
        }
        if(ids.size()!=106552)throw logic_error("size");
        for(int i:ids)for(int j:out[i])if(!live[j])throw logic_error("hole");
    }
    vector<int> cut(int mode){
        vector<int> core,tag(n),dfs,visited;
        vector<char> closed(n);
        for(int i:ids)for(int j:out[i])
            if(!closed[j] && tie(steps[j],j)>=tie(steps[i],i)){
                closed[j]=1;
                core.push_back(j);
            }
        auto score=[&](int a){
            int x=in[a].size(),y=out[a].size();
            switch(mode){
              case 0:return x*y;
              case 1:return x;
              case 2:return steps[a];
              case 3:return -steps[a];
              case 4:return min(x,y);
              case 5:return int(x*y*64/(steps[a]+1));
              case 6:return int(x*y*steps[a]);
              default:throw invalid_argument("mode");
            }
        };
        sort(core.begin(),core.end(),[&](int i,int j){return pair(score(i),i)<pair(score(j),j);});
        int64_t examined=0;vector<int> keep;
        for(int i:core){
            dfs.clear();dfs.push_back(i);
            bool cycle=false;
            while(!dfs.empty()&&!cycle){
                int s=dfs.back();dfs.pop_back();
                for(int u:out[s]){
                    examined++;
                    if(u==i){cycle=true;break;}
                    if(!closed[u]&&tag[u]!=i){tag[u]=i;dfs.push_back(u);}
                }
            }
            if(!cycle)closed[i]=0;
            else keep.push_back(i);
        }
        cout<<"order="<<mode<<" initial="<<core.size()<<" feedback="<<keep.size()<<" visits="<<examined<<endl;
        sort(keep.begin(),keep.end());
        return keep;
    }
    void write(const char* path,const vector<int>&core){
        vector<int> count(n),order;
        vector<char> fixed(n);
        for(int i:core)fixed[i]=1;
        for(int i:ids)if(!fixed[i]){
            for(int j:out[i])count[i]+=!fixed[j];
            if(!count[i])order.push_back(i);
        }
        for(size_t k=0;k<order.size();k++)for(int i:in[order[k]])
            if(!fixed[i]&&--count[i]==0)order.push_back(i);
        if(order.size()+core.size()!=ids.size())throw logic_error("cycle");
        ofstream f(path);
        f<<core.size()<<'\n';
        for(int i:core)f<<i<<'\n';
        for(int i:order)f<<i<<'\n';
        f.close();
        if(!f)throw runtime_error("save");
    }
};
}
int main(int argc,char**argv)try{
    static_assert(endian::native==endian::little);
    if(argc<3||argc>4)throw invalid_argument("feedback policy.bin order.txt [mode]");
    Graph g(argv[1]);vector<int> best;
    for(int m=0;m<=6;++m)if(argc==3||m==stoi(argv[3])){
        auto v=g.cut(m);
        if(best.empty()||v.size()<best.size())best.swap(v);
    }
    g.write(argv[2],best);
}catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
