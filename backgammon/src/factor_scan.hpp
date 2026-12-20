#pragma once
// Visit every mandatory prefix in order of bar count. Both wide
// interval replay and post-Crawford replay need the least upper
// endpoint and the least competing lower endpoint for every roll.
#include "factor_prices.hpp"
namespace factor_audit {
constexpr U indexMask=cost-1;
struct Choice{
    U best=no,rival=no;
    // Prioritize number used and higher die. Within that restriction,
    // minimize (upper, ID), and keep the smallest rival lower endpoint.
    inline void insert(U z,const Interval *db){
        if(z==best||z==rival||z==no)return;
        if(z/cost!=best/cost||best==no){
            if(z<best){best=z;rival=no;}
            return;
        }
        W u=db[z&indexMask].r,v=db[best&indexMask].r;
        if(u<v||(u==v&&z<best))swap(z,best);
        if(rival==no||db[z&indexMask].l<db[rival&indexMask].l)rival=z;
    }
    inline void merge(Choice b,const Interval *db){
        insert(b.best,db);insert(b.rival,db);
    }
};
using Six=array<Choice,6>;
struct Scan:Prices{
    vector<Six*> cached;
    unique_ptr<Six[]> pool;
    int bit[6][6]{};
    Scan(int n,bool late):Prices(n,late){
        int j=0;
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++)bit[d][e]=bit[e][d]=j++;
    }
    void prepare(){
        W sz=W(m-marked+omp_get_max_threads())*m;
        pool.reset(new Six[sz]);cached.resize(m);
        cout<<"grid="<<W(m)*m*sizeof(Interval)<<" suffix="<<sz*sizeof(Six)
            <<" iteration="<<last<<endl;
        for(int y=marked;y<m;y++)cached[y]=pool.get()+W(y-marked)*m;
    }
    template<class F>
    W scan(int y,F&& emit){
        if(y<marked)cached[y]=pool.get()+W(m-marked+omp_get_thread_num())*m;
        auto store=cached[y];
        auto db=table.get();
        store[0].fill({2*cost+end(y),no});
        W prefixes=0;
        for(int x=1;x<m;++x)if(legal(x,y)){
            array<Choice,15> mixed;
            mixed.fill({3*cost+child(x,y),no});
            Six two,four{};
            two.fill({2*cost+child(x,y),no});
            auto &l=moves[x];
            for(int i=0;i<l.count;i++){
                auto a=l.steps[i];
                int b=landing[y][a.touch];if(b<0)continue;
                int t=a.child,d=a.die;
                U stop=child(t,b);
                two[d].insert(stop+cost,db);
                for(int e=0;e<d;e++)mixed[key[d][e]].insert(stop+cost,db);
                for(int e=d+1;e<6;e++)mixed[key[d][e]].insert(stop+2*cost,db);
                auto &k=moves[t];
                for(int j=0;j<k.count;j++){
                    auto c=k.steps[j];
                    int z=landing[b][c.touch];if(z<0)continue;
                    ++prefixes;
                    U v=child(c.child,z);
                    if(c.die==d){
                        two[d].insert(v,db);
                        four[d].merge(cached[z][c.child][d],db);
                    }else mixed[key[d][c.die]].insert(v,db);
                }
            }
            store[x]=two;
            emit(x,mixed,two,four);
        }
        return prefixes;
    }
};
}
