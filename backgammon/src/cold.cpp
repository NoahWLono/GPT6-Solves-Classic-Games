// Plan the cost of keeping packed old columns in secondary storage
// only over long gaps between full-column accesses.
#include "bear.hpp"
#include <numeric>
#include <iomanip>
#include <deque>
#include <set>
using namespace std;
using namespace bg;
using I=int64_t;
struct Counts{
    I live=0,hot=0,cold=0,n=0;
    void add(I bytes,bool memory,int s){
        live+=bytes*s;
        if(memory)hot+=bytes*s;
        else{cold+=bytes*s;n+=s;}
    }
};
int main(int argc,char **argv){
    int n=argc>1?stoi(argv[1]):15;
    Graph g(n);
    int N=g.boards.size();
    for(int mode=0;mode<2;mode++){
        vector<int> index(N),rank(N),w(N);
        iota(index.begin(),index.end(),0);
        if(mode)sort(index.begin(),index.end(),[&](int i,int j){
            return pair(g.men[i],i)<pair(g.men[j],j);
        });
        for(int i=0;i<N;i++){
            rank[index[i]]=i;w[i]=4*(2*g.depth[index[i]]/3+1);
        }
        // Ordered accesses other than one new element of every column per step.
        vector<vector<int>> use(N);
        for(int i=1;i<N;i++)
            for(auto &r:g.next[index[i]])for(Id c:r)if(c){
                auto &v=use[rank[c]];
                if(v.empty()||v.back()!=i)v.push_back(i);
            }
        for(int gap:{100,200,400,800,1200,1600,2000,3000,4000,5000,8000}){
            vector<Counts> delta(N+1);
            I write=0,read=0,parts=0;
            for(int i=1;i<N;i++){
                int p=i;
                for(int j:use[i]){
                    bool hot=j-p<=gap;
                    delta[p].add(w[i],hot,1);
                    delta[j].add(w[i],hot,-1);
                    if(!hot){
                        parts++;
                        write+=I(w[i])*(N-p-1);
                        read+=I(w[i])*(N-j)+(I(w[i])*(j-p));
                    }
                    p=j;
                }
            }
            Counts cur;
            I pm=0,pd=0;
            for(int i=1;i<N;i++){
                cur.hot+=delta[i].hot;
                cur.cold+=delta[i].cold;
                cur.n+=delta[i].n;
                pm=max(pm,cur.hot*(N-i-1)+cur.cold*min(N-i-1,256));
                pd=max(pd,cur.cold*(N-i-1));
            }
            cout<<"mode="<<mode<<" threshold="<<gap<<" peakGB="<<fixed<<setprecision(3)
                <<pm/1e9<<" diskGB="<<pd/1e9<<" writtenGB="<<write/1e9<<" readGB="<<read/1e9
                <<" spills="<<parts<<endl;
        }
    }
}
