#pragma once
// Shared by the two independent audit precisions. No solver code.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
#include <omp.h>
namespace factor_audit {
using namespace std;
using U=uint32_t;
using W=uint64_t;
using Clock=chrono::steady_clock;
static_assert(endian::native==endian::little);
inline void need(bool b,const char* what){if(!b)[[unlikely]]throw runtime_error(what);}
constexpr U no=UINT32_MAX,cost=1u<<30;
struct Edge{uint16_t child;uint8_t touch,die;};
struct Actions{int count=0;Edge steps[24];};
struct Men{
    U occupied=0,conflict=0;
    int rear=0;
    array<int,26> count{};
    void add(int j){++count[j];}
    void change(int from,int to){--count[from];++count[to];}
    int rank()const{
        // Add C(p+i-1,i) for every occurrence in slot i, starting at one.
        int id=0,slot=0;
        for(int p=0;p<=25;p++)for(int j=0;j<count[p];j++){
            int term=1;++slot;
            for(int k=1;k<=slot;k++)term=term*(p+k-1)/k;
            id+=term;
        }
        return id;
    }
};
struct Catalog{
    int n,m;
    vector<Men> man;
    vector<array<int,25>> landing;
    vector<Actions> moves;
    vector<vector<int>> bars;
    int key[6][6]{};
    int marked=-1;
    explicit Catalog(int count):n(count),bars(n+1){
        need(n>=1&&n<=4,"count");
        m=array{1,26,351,3276,23751}[n];
        man.resize(m);landing.resize(m);moves.resize(m);
        Men x;
        int id=0;
        enumerate(x,25,n,id);
        need(id==m,"coverage");
        for(int a=0;a<m;++a){
            auto &s=man[a];bars[s.count[25]].push_back(a);
            if(s.count[25]&&marked<0)marked=a;
            for(int p=1;p<=25;p++)if(s.count[p]){
                s.rear=p;s.occupied|=1u<<p;
                if(p<25)s.conflict|=1u<<(25-p);
            }
            for(int j=0;j<=24;j++){
                auto t=s;int y=a;
                if(j&&s.count[j]>=2)y=-1;
                else if(j&&s.count[j]){t.change(j,25);y=t.rank();need(y>a&&y<m,"hit");}
                landing[a][j]=y;
            }
            for(int p=25;p>=1;--p)if(s.count[p]){
                for(int d=6;d>=1;--d){
                    int q=p-d;
                    if(q<=0){
                        if(s.rear>6||(q<0&&s.rear>p))continue;
                        q=0;
                    }
                    auto t=s;t.change(p,q);int child=t.rank();
                    need(0<=child&&child<a,"forward step");
                    auto &l=moves[a];
                    need(l.count<24,"too many steps");
                    l.steps[l.count++]={uint16_t(child),uint8_t(q?25-q:0),uint8_t(d-1)};
                }
                if(s.count[25])break;
            }
        }
        int j=0;
        for(int e=0;e<6;e++)for(int d=0;d<e;d++)key[d][e]=key[e][d]=j++;
    }
    void enumerate(Men &x,int q,int slots,int &index){
        if(slots==0){
            need(index<m&&x.rank()==index,"failed ranking");
            man[index++]=x;
        }else for(int i=0;i<=q;i++){
            x.add(i);enumerate(x,i,slots-1,index);--x.count[i];
        }
    }
};
}
