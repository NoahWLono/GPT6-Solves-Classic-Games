// Produce a sufficient stake-drift certificate from just the lower table.
// A small negative perturbation h/8192 of the successor value makes the
// ordinary checker maximization bound every competitive move's weight.
#include "factor_grid.hpp"
namespace factor {
using namespace std;
struct Drift:Coupled<U>{
    static constexpr U Q=1u<<26,K=8192,shift=13,H=1u<<shift,flag=1u<<31;
    static_assert(H*K==Q);
    static constexpr U margin=512,width=256;
    unique_ptr<U[]> base[2];
    Size cut=0;
    U divisor=0;
    Drift(int n,bool late):Coupled(n,late,false){}
    void start(const string& file){
        init(file);
        insist(!(k&1),"expected even lower endpoint");
        cut=k;k=0;divisor=S/Q;
        for(auto& b:base)b.reset(new U[live+N]);
        // Record rounded-down prices. The top bit on the B side
        // retains all possible double-and-take branches in the box.
        #pragma omp parallel for
        for(Size j=0;j<live;j++){
            auto a=A[j],b=B[j];
            int64_t x=int64_t(a)-bias,y=int64_t(b)-bias;
            bool keep=2*x<=S+margin&&2*(x+width)+margin>=y;
            auto convert=[&](U z){return 1+(4-(late?1:3))*Q+(z-1)/divisor;};
            A[j]=base[0][j]=convert(a);
            B[j]=convert(b);base[1][j]=B[j]|(keep?flag:0);
        }
        S=Q;bias=1+4*Q;
        cerr<<"cutoff="<<cut<<" margin="<<margin<<" widthLimit="<<width
            <<" multiplier="<<K<<" extra="<<2*live*sizeof(U)<<endl;
    }
    template<bool roller>U pass(U* grid,const U* next,Size& total){
        U allowance=(roller?2*margin+width:margin)/divisor;
        auto drift=[&](V v,Mask valid,U home,U physical,U& peak,Size& sum){
            V l=expand(valid,base[roller].get()+home,bias);
            V p=_mm512_and_si512(l,lit(flag-1));
            V r=_mm512_max_epi32(lit(0),sub(Core::add(v,lit(allowance)),p));
            V w=_mm512_srli_epi32(Core::add(r,lit(H-1)),shift);
            if constexpr(roller){
                V a=expand(valid,base[0].get()+home,bias);
                V b=expand(valid,next+physical,bias);
                V h=_mm512_srli_epi32(sub(a,b),shift);
                V alt=sub(Core::add(h,h),lit(2));
                w=_mm512_mask_max_epi32(w,_mm512_cmpgt_epi32_mask(lit(0),l),w,alt);
            }
            V ans=Core::add(w,lit(1));
            peak=max(peak,U(_mm512_mask_reduce_max_epu32(valid,ans)));
            sum+=U(_mm512_mask_reduce_add_epi32(valid,ans));
            return sub(p,_mm512_slli_epi32(ans,shift));
        };
        return transform(grid,nullptr,true,drift,total);
    }
    void dump(const string& name,Size peak){
        if(name=="-")return;
        auto tmp=name+".part";
        ofstream f(tmp,ios::binary);
        Header h{0x31485344,Size(n),late,cut,Size(divisor)*Q,Size(m),live,peak};
        f.write((const char*)h.data(),sizeof h);
        for(int r=0;r<2;r++){
            U* grid=r?B.get():A.get();
            #pragma omp parallel for
            for(int a=0;a<groups;a++)for(int b=0;b<groups;b++){
                const auto &w=map[a*groups+b];
                U top=0;
                for(auto v:w.row)top+=popcount(v);
                U u=where(a,b);
                for(U j=0;j<top;j++)
                    grid[u+j]=((base[r][w.offset+j]&(flag-1))-grid[u+j])/H;
            }
            transfer<uint16_t,false>(f,grid);
        }
        f.close();insist(f&&rename(tmp.c_str(),name.c_str())==0,"output");
    }
    void solve(const string& file,const string& out,int limit){
        auto startTime=Clock::now();
        start(file);
        Size previous=0;
        for(int i=0;i<limit;i++){
            Size sum=0;
            U pa=pass<false>(B.get(),nullptr,sum);
            insist(pa<=K,"A weight overflow");
            U pb=pass<true>(A.get(),B.get(),sum);
            insist(pb<=K,"B weight overflow");
            A.swap(B);k++;
            cerr<<"iteration="<<k<<" peaks="<<pa<<","<<pb<<" sum="<<sum
                <<" time="<<chrono::duration<double>(Clock::now()-startTime).count()<<endl;
            insist(sum>=previous,"weight decrease");
            if(sum==previous){dump(out,max(pa,pb));return;}
            previous=sum;
        }
        throw runtime_error("iteration budget");
    }
};
}
int main(int argc,char **argv)try{
    using namespace factor;
    insist(argc==5||(argc==6&&string(argv[5])=="late"),"factor_drift N lower out limit [late]");
    Drift(stoi(argv[1]),argc==6).solve(argv[2],argv[3],stoi(argv[4]));
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
