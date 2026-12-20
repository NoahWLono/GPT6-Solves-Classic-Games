// Batched Bellman iteration without the contact graph. The checker step
// need only remember the opposing result when a blot is hit. All such
// results contain a bar man. See docs/factor.md for the induction.
#include "factor_ops.hpp"
#include <immintrin.h>
#include <omp.h>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <cstring>
#include <memory>
namespace factor {
struct Sweep:Domain,Ops<U>{
    bool late;
    U S,bias;
    Size rows,barCells,workCells;
    unique_ptr<Block[]> scratch;
    unique_ptr<Row[]> old,nextGrid;
    U k=0;
    explicit Sweep(int n,bool single):Domain(n,16),late(single),S(1u<<(late?28:27)),
        bias((late?1:3)*S+1),rows(Size(groups)*m),barCells(Size(groups-first)*m),
        workCells(Size(omp_get_max_threads())*m){
        insist((barCells-1)*19*16+15<INT32_MAX,"gather offset");
        cerr<<"sides="<<m<<" live="<<live<<" groups="<<groups<<" cached="<<groups-first
            <<" tasks=";
        for(auto &t:tasks)cerr<<t.size()<<",";
        cerr<<" grid="<<rows*sizeof(Row)<<" working="<<2*rows*sizeof(Row)+(barCells+workCells)*sizeof(Block)
            <<" scale="<<S<<endl;
    }
    File header(U i)const{return {0x31465344,U(n),late,i,S,bias,U(m),U(groups)};}
    void init(string resume){
        old.reset(new Row[rows]);nextGrid.reset(new Row[rows]);
        // Some entirely invalid groups are skipped. Initialize once so
        // even unused lanes in a blended load have defined contents.
        scratch.reset(new Block[barCells+workCells]());
        if(resume.empty()){
            #pragma omp parallel for
            for(Size i=0;i<rows;++i)_mm512_store_si512(old[i].x,lit(1));
        }else{
            ifstream f(resume,ios::binary);
            File h{};
            f.read((char*)h.data(),sizeof(h));
            k=h[3];insist(h==header(k),"header");
            f.read((char*)old.get(),sizeof(Row)*rows);
            insist(f&&f.peek()==EOF,"grid length");
            for(Size i=0;i<rows;++i)for(U u:old[i].x)insist(1<=u&&u<2*bias,"grid range");
        }
    }
    void save(const string &name,const Row* v,U step)const{
        if(name=="-")return;
        string tmp=name+".part";
        ofstream f(tmp,ios::binary);
        auto h=header(step);
        f.write((char*)h.data(),sizeof h);
        f.write((char*)v,sizeof(Row)*rows);f.close();
        insist(f&&rename(tmp.c_str(),name.c_str())==0,"cannot write grid");
    }
    void tile(int g,bool up,U &gap,Size &count){
        Block *all=scratch.get();
        Block *local=all+(g>=first?Size(g-first)*m:barCells+Size(omp_get_thread_num())*m);
        Kernel kernel(*this,g,late,bias,S,all,local);
        Size out=Size(g)*m;
        _mm512_store_si512(nextGrid[out].x,lit(bias));
        // Old price has opposite orientation. Stage one transposed microtile
        // at a time, so each incoming cache line is used before proceeding.
        V biggest=lit(0);
        for(int a0=0;a0<m;a0+=16){
            int lim=min(m,a0+16);
            auto in=old.get()+Size(a0/16)*m+16*g;
            Row rev[16]{};
            for(int j=0;j<16&&g*16+j<m;j++)
                for(int t=0;t<16;t++)rev[t].x[j]=in[j].x[t];
            for(int a=max(1,a0);a<lim;a++){
                const Turn &tr=turn[a];
                Mask valid=kernel.valid(tr);
                count+=popcount(unsigned(valid));
                if(!valid){
                    _mm512_store_si512(nextGrid[out+a].x,lit(bias));
                    continue;
                }
                V prior=_mm512_load_si512(old[out+a].x);
                V x=_mm512_sub_epi32(lit(2*bias),_mm512_load_si512(rev[a-a0].x));
                // Missing lanes at the end of the final tile never feed legal lanes.
                x=_mm512_mask_mov_epi32(lit(bias),kernel.liveB,x);
                V result=_mm512_mask_mov_epi32(lit(bias),valid,kernel.eval(a,tr,x,up,valid));
                _mm512_store_si512(nextGrid[out+a].x,result);
                V width=up?_mm512_sub_epi32(result,prior):_mm512_sub_epi32(prior,result);
                biggest=_mm512_mask_max_epu32(biggest,valid,biggest,width);
            }
        }
        gap=max(gap,_mm512_reduce_max_epu32(biggest));
    }
    U step(){
        U width=0;Size count=0;
        bool up=!(k&1);
        for(const auto &group:tasks){
            #pragma omp parallel for schedule(dynamic,1) reduction(max:width) reduction(+:count)
            for(int g:group)tile(g,up,width,count);
        }
        insist(live==count,"invalid coverage");
        insist(width<2*bias,"crossed bounds");
        k++;old.swap(nextGrid);return width;
    }
};
}
int main(int argc,char **argv)try{
    using namespace factor;
    insist(argc>=4,"factor N outBase steps [late] [from=FILE] [every=K] [gap=G] [plan]");
    string name=argv[2],file;
    int n=stoi(argv[1]),steps=stoi(argv[3]),every=0;
    bool late=false,plan=false;
    U tolerance=0;
    for(int i=4;i<argc;i++){
        string s=argv[i];
        if(s=="late")late=true;
        else if(s=="plan")plan=true;
        else if(s.starts_with("from="))file=s.substr(5);
        else if(s.starts_with("every="))every=stoi(s.substr(6));
        else if(s.starts_with("gap="))tolerance=stoul(s.substr(4));
        else throw runtime_error("option");
    }
    auto t=Clock::now();
    Sweep g(n,late);
    if(plan)return 0;
    insist(steps>0&&every>=0,"run length");
    g.init(file);
    for(int i=1;i<=steps;i++){
        auto before=Clock::now();
        U gap=g.step();
        auto now=Clock::now();
        cerr<<"step="<<g.k<<" width="<<gap<<" time="<<chrono::duration<double>(now-before).count()
            <<" total="<<chrono::duration<double>(now-t).count()<<endl;
        if(i==steps||gap<=tolerance){
            if(name!="-"){
                g.save(name+".prev",g.nextGrid.get(),g.k-1);
                g.save(name+".last",g.old.get(),g.k);
            }
            break;
        }
        if(every&&g.k%every==0&&name!="-")g.save(name+".save",g.old.get(),g.k);
    }
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
