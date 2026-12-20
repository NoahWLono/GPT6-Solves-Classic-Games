#include "factor_ops.hpp"
#include <random>
using namespace factor;
int main()try{
    constexpr Size top=36*(6*(Size(1)<<56)+1)+35;
    mt19937_64 rng(65);
    for(int k=0;k<200000;k++){
        alignas(64) Size z[8],out[8];
        for(auto &x:z)x=rng();
        z[0]=k;z[1]=top-k;z[2]=UINT64_MAX-k;
        z[3]=z[3]/36*36;z[4]=z[3]-1;
        V v=_mm512_load_si512(z);
        _mm512_store_si512(out,Ops<Size>::quotient(v));
        for(int i=0;i<8;++i)insist(out[i]==z[i]/36,"wide division");
        constexpr Size small=36*(6*(Size(1)<<27)+1)+35;
        for(auto &x:z)x%=small+1;
        v=_mm512_load_si512(z);
        _mm512_store_si512(out,Ops<U>::quotient(v));
        for(int i=0;i<8;++i)insist(out[i]==z[i]/36,"narrow division");
    }
    cout<<"3200000 integer divisions agreed"<<endl;
}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}
