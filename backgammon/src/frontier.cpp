// Plan the peak of a triangular sweep. Each child k is retained until
// its last reader, for currently unprocessed rollers only.
#include "bear.hpp"
#include <numeric>
#include <cmath>
using namespace bg;
using namespace std;
int main(int argc,char**argv){
    Graph g(argc==2?stoi(argv[1]):15);
    int N=g.boards.size();
    vector<int> twos(N);
    for(int i=1;i<N;i++)for(int r=0;r<21;r++)for(int k:g.next[i][r])
        twos[i]=max(twos[i],twos[k]+(weight(r)==1?2:1));
    for(int mode=0;mode<6;mode++){
        vector<int> order(N),rank(N);
        iota(order.begin(),order.end(),0);
        auto score=[&](int i){
            int p=pips(g.boards[i]),c=active(g.boards[i]);
            switch(mode){
            case 0:return p;
            case 1:return g.depth[i]*100+p;
            case 2:return c*100+p;
            case 3:return int(g.boards[i]);
            case 4:return p+3*c;
            default:return p+8*c;
            }
        };
        sort(order.begin(),order.end(),[&](int a,int b){return pair(score(a),a)<pair(score(b),b);});
        for(int i=0;i<N;i++)rank[order[i]]=i;
        vector<int> last(N);
        for(int i=1;i<N;i++)for(auto &r:g.next[i])for(int k:r){
            if(rank[k]>=rank[i])throw logic_error("DAG");
            last[rank[k]]=max(last[rank[k]],rank[i]);
        }
        array<int64_t,9> sum{},peak{};
        vector<array<int64_t,9>> retire(N+2);
        int at=0;
        for(int i=1;i<N;i++){
            int j=order[i],d=g.depth[j],b=twos[j];
            int bits=3+int(2*d*log2(36.));
            int tight=3+int(b+2*d+4*d*log2(3.));
            int width[]={1,(bits+7)/8,(tight+7)/8,8*((tight+63)/64),4*((bits+31)/32),2*((bits+15)/16),4*(d/3+1),2*((2*d+3)/3),8*((2*d+12)/12)};
            for(int r=0;r<9;r++){
                sum[r]-=retire[i][r];
                if(last[i]>i){
                    sum[r]+=width[r];
                    retire[last[i]][r]+=width[r];
                }
                int64_t size=sum[r]*(N-1-i);
                if(r==1&&size>peak[r])at=i;
                peak[r]=max(peak[r],size);
            }
        }
        cout<<"mode="<<mode<<" index="<<at<<" peak=";
        for(auto p:peak)cout<<p<<' ';
        cout<<"\n";
    }
}
