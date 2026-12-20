// Workload probe only. Every benchmarked group faces the real legal
// first moves and collision patterns. External table locations are
// compacted to save memory, with synthetic scores in their slots.
#include "factor_ops.hpp"
#include <memory>
using namespace factor;
template<typename T> void run(){
    using F=Ops<T>;
    using B=typename F::Block;
    constexpr int slots=F::slots;
    Domain graph(4,slots);
    constexpr int budget=20;
    unique_ptr<B[]> table(new B[Size(budget+1)*graph.m]);
    B *common=table.get(),*local=common+budget*graph.m;
    auto pairs=graph.next;
    const T S=T(1)<<(F::wide?56:27),bias=3*S+1;
    memset(common,1,Size(budget+1)*graph.m*sizeof(B));
    int samples=0,miss=0;
    Size rows=0;
    auto start=Clock::now();
    V accum=F::lit(0);
    for(int trial=0;trial<224;trial++){
        int g=1+(trial*967)%(graph.first-1);
        vector<int>rank(graph.groups-graph.first);
        int cnt=0;
        for(int i=g*slots;i<(g+1)*slots;i++){
            graph.next[i]=pairs[i];
            for(int& t:graph.next[i])if(t>=graph.nb){
                int a=t/slots-graph.first;
                if(rank[a]==0)rank[a]=++cnt;
                t=(graph.first+rank[a]-1)*slots+(t%slots);
            }
        }
        if(cnt>budget){miss++;continue;}
        for(int i=0;i<cnt;++i)graph.level[graph.first+i]=0;
        graph.level[g]=1;
        typename F::Kernel kernel(graph,g,false,bias,S,common,local);
        for(int a=1;a<graph.m;a++){
            auto valid=kernel.valid(graph.turn[a]);rows+=popcount(unsigned(valid));
            if(!valid)continue;
            V prior=F::lit(bias+a);
            auto v=kernel.eval(a,graph.turn[a],prior,false,valid);
            accum=F::add(accum,F::blend(valid,F::lit(0),v));
        }
        samples++;
    }
    cout<<sizeof(T)<<" sampled="<<samples<<" skipped="<<miss<<" rows="<<rows<<" check="<<_mm512_reduce_add_epi64(accum)
        <<" time="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
int main(){
    run<U>();
    run<uint64_t>();
}
