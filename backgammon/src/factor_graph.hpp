#pragma once
// Colex rank. An opposing hit always increases the number on the bar.
// A checker step always strictly lowers the roller's side ID, even a hit.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace factor {
using namespace std;
using Side=array<int,4>;
using U=uint32_t;
using Size=uint64_t;
static_assert(endian::native==endian::little);
inline void insist(bool b,const char* s){if(!b)[[unlikely]]throw runtime_error(s);}
struct Step{uint16_t child;uint8_t point;};
struct List{array<Step,4> a;int count=0;};
struct Turn{array<List,6> play;array<uint8_t,4> conflict{};};
struct Domain{
    int n,m=0,nb=0,groups=0,first=0,layers=0;
    vector<Side> side;
    vector<Turn> turn;
    vector<array<int,25>> next;
    vector<int> level;
    vector<vector<int>> tasks;
    Size live=0;
    int rank(Side x)const{
        int a=x[4-n],b=n>1?x[5-n]:0,c=n>2?x[6-n]:0,d=n>3?x[7-n]:0;
        return a+b*(b+1)/2+c*(c+1)*(c+2)/6+d*(d+1)*(d+2)*(d+3)/24;
    }
    explicit Domain(int count,int lanes):n(count){
        insist(n>=1&&n<=4,"requires one through four checkers");
        for(int d=0;d<=25;d++)
          for(int c=0;c<=(n>1?d:0);c++)
            for(int b=0;b<=(n>2?c:0);b++)
              for(int a=0;a<=(n>3?b:0);a++){
                Side x{a,b,c,d};
                insist(rank(x)==m,"rank");side.push_back(x);
                if(d<25)nb++;
                m++;
              }
        first=nb/lanes;groups=(m+lanes-1)/lanes;
        next.resize(m);turn.resize(m);
        for(int a=0;a<m;++a){
            auto x=side[a];
            for(int i=0;i<4;i++){
                int p=x[i];
                turn[a].conflict[i]=p&&p!=25?25-p:0;
                if(!p||(i&&x[i-1]==p)||(x[3]==25&&p<25))continue;
                for(int d=1;d<=6;d++){
                    int q=max(0,p-d);
                    if(!q && (x[3]>6 || (d>p && p!=x[3])))continue;
                    Side z=x;z[i]=q;sort(z.begin(),z.end());
                    int t=rank(z);insist(0<=t&&t<a,"step order");
                    auto &l=turn[a].play[d-1];
                    l.a[l.count++]={uint16_t(t),uint8_t(q?25-q:0)};
                }
            }
            next[a][0]=a;
            for(int p=1;p<=24;p++){
                int k=std::count(x.begin(),x.end(),p);
                int t=k?-1:a;
                if(k==1){
                    Side z=x;*find(z.begin(),z.end(),p)=25;
                    sort(z.begin(),z.end());t=rank(z);
                    insist(t>=nb&&t>a&&t<m,"bar order");
                }
                next[a][p]=t;
            }
        }
        level.resize(groups);
        for(int g=groups;g-->0;){
            for(int b=g*lanes;b<min(m,lanes*g+lanes);++b)
                for(int t:next[b])if(t/lanes>g)
                    level[g]=max(level[g],1+level[t/lanes]);
            layers=max(layers,level[g]+1);
        }
        tasks.resize(layers);
        for(int g=groups;g-->0;)tasks[level[g]].push_back(g);
        for(int i=0;i<=n;++i)for(int j=0;j<=n;++j)
            live+=choose(24,i)*choose(24-i,j)*choose(n+1,i+1)*choose(n+1,j+1);
        live-=2*m-1;
    }
    static Size choose(int a,int b){
        Size z=1;for(int j=1;j<=b;j++)z=z*(a+1-j)/j;return z;
    }
    int award(int b,bool late)const{
        return late||!side[b][4-n]?1:side[b][3]>=19?3:2;
    }
    // A remote cache read always follows a hit. In the moving side's
    // old row the landing point must have been empty, since the
    // opponent occupied its reflection. Keep the terminal sentinel too.
    vector<uint8_t> after_hit()const{
        vector<uint8_t> need(m);
        need[0]=1;
        for(int a=1;a<m;a++)for(const auto &l:turn[a].play)
            for(int z=0;z<l.count;z++){
                auto [u,p]=l.a[z];
                if(p && next[a][25-p]==a)need[u]=1;
            }
        return need;
    }
};
}
