#pragma once
#include "factor_graph.hpp"
#include <immintrin.h>
#include <chrono>
#include <cstring>
namespace factor {
using V=__m512i;
using Clock=chrono::steady_clock;
using File=array<U,16>;
// The computation within one turn is common to both precisions. A credit
// in the two high bits takes precedence over every monetary difference.
template<class T> struct Ops {
    static constexpr bool wide=sizeof(T)==8;
    static constexpr int slots=64/sizeof(T);
    using Mask=conditional_t<wide,__mmask8,__mmask16>;
    static constexpr T tag=T(1)<<(sizeof(T)*8-2),payload=tag-1;
    struct alignas(64) Row{T x[slots];};
    struct Block{V base,one[6],two[6],three[6];};
    static_assert(sizeof(Block)==19*64&&sizeof(Row)==64);
    static inline V lit(T x){
        if constexpr(wide)return _mm512_set1_epi64(x);
        else return _mm512_set1_epi32(x);
    }
    static inline V add(V a,V b){
        if constexpr(wide)return _mm512_add_epi64(a,b);
        else return _mm512_add_epi32(a,b);
    }
    static inline V high(V a,V b){
        if constexpr(wide)return _mm512_max_epu64(a,b);
        else return _mm512_max_epu32(a,b);
    }
    static inline V blend(Mask m,V a,V b){
        if constexpr(wide)return _mm512_mask_blend_epi64(m,a,b);
        else return _mm512_mask_blend_epi32(m,a,b);
    }
    static inline Mask test(V a,V b){
        if constexpr(wide)return _mm512_test_epi64_mask(a,b);
        else return _mm512_test_epi32_mask(a,b);
    }
    static inline V keep(V a,V b){return blend(test(b,b),a,b);}
    static inline V unpack(V x){return _mm512_and_si512(x,lit(payload));}
    static inline V extend(V x,V next){
        Mask m=test(next,next);
        if constexpr(wide)return _mm512_mask_add_epi64(x,m,next,lit(tag));
        else return _mm512_mask_add_epi32(x,m,next,lit(tag));
    }
    static inline V quotient(V z){
        if constexpr(wide){
            // s < 2^62. floor(s/9) is the high half of s*(2^64+2)/9
            // because the correction is <1/18. Use four 32-bit products.
            V s=_mm512_srli_epi64(z,2),hi=_mm512_srli_epi64(s,32);
            V l=lit(0x71c71c72),h=lit(0x1c71c71c);
            V p=add(_mm512_mul_epu32(hi,l),_mm512_srli_epi64(_mm512_mul_epu32(s,l),32));
            V q=add(_mm512_mul_epu32(s,h),_mm512_and_si512(p,lit(0xffffffff)));
            return add(_mm512_mul_epu32(hi,h),add(_mm512_srli_epi64(p,32),_mm512_srli_epi64(q,32)));
        }else{
            // z <= 36*(6*2^27+1)+35. u=z/8 fits uint32. For every such u,
            // floor(u*954437177/2^33)=floor(u/9) since 9*954437177=2^33+1.
            V u=_mm512_srli_epi64(z,3);
            V h=_mm512_srli_epi64(_mm512_mul_epu32(u,lit(954437177)),33);
            V r=_mm512_sub_epi64(z,_mm512_mul_epu32(h,lit(72)));
            V twice=_mm512_slli_epi64(h,1);
            return _mm512_mask_add_epi64(twice,_mm512_cmpgt_epi64_mask(r,_mm512_set1_epi64(35)),
                                         twice,_mm512_set1_epi64(1));
        }
    }
    struct Total{
        V a=_mm512_setzero_si512(),b=_mm512_setzero_si512();
        inline void push(V v){
            if constexpr(wide)a=add(a,v);
            else{
                a=_mm512_add_epi64(a,_mm512_and_si512(v,_mm512_set1_epi64(0xffffffffull)));
                b=_mm512_add_epi64(b,_mm512_srli_epi64(v,32));
            }
        }
        inline V price(bool up){
            V extra=_mm512_set1_epi64(up?35:0);
            V result=quotient(_mm512_add_epi64(a,extra));
            if constexpr(wide)return result;
            else return _mm512_or_si512(result,_mm512_slli_epi64(quotient(_mm512_add_epi64(b,extra)),32));
        }
    };
    struct Fetch{
        Mask hit=0,blocked=0;
        int same=-1;
        V offset{};
        template<int type> inline V get(const V* src,const V *base)const{
            V x=*src;
            if constexpr(type==0)return x;
            if constexpr(type==2){
                T word;
                memcpy(&word,reinterpret_cast<const unsigned char*>(base)+Size(same)*sizeof(T),sizeof(T));
                x=blend(hit,x,lit(word));
            }
            if constexpr(type==3){
                if constexpr(wide)x=_mm512_mask_i64gather_epi64(x,hit,offset,base,8);
                else x=_mm512_mask_i32gather_epi32(x,hit,offset,base,4);
            }
            return blend(blocked,x,lit(0));
        }
    };
    struct Bundle{
        V z=_mm512_setzero_si512();
        V a[6]={},b=_mm512_setzero_si512(),c=_mm512_setzero_si512();
        template<int type>
        inline __attribute__((always_inline)) void take(const Block &src,const Block* bybar,
                                                        const Fetch &f,int d){
            z=high(z,f.template get<type>(&src.base,&bybar->base));
            #pragma GCC unroll 6
            for(int e=0;e<6;++e)
                a[e]=high(a[e],f.template get<type>(src.one+e,bybar->one+e));
            b=high(b,f.template get<type>(src.two+d,bybar->two+d));
            c=high(c,f.template get<type>(src.three+d,bybar->three+d));
        }
    };
    struct Kernel{
        Fetch plan[25]{};
        Mask collide[25]={};
        Mask liveB=0;
        Block *all,*local;
        Kernel(const Domain &graph,int g,bool late,T bias,T scale,Block *base,Block *work)
            :all(base),local(work){
            int m=graph.m;
            for(int q=0;q<=24;++q){
                Row addr{};
                auto &p=plan[q];
                int common=-1;
                for(int j=0;j<slots;++j){
                    int b=slots*g+j;
                    if(b>=m||b==0)continue;
                    liveB|=Mask(1<<j);
                    int t=graph.next[b][q];
                    if(t==b)continue;
                    collide[q]|=Mask(1<<j);
                    if(t<0){p.blocked|=Mask(1<<j);continue;}
                    insist(t/slots>=graph.first&&(t/slots==g||graph.level[t/slots]<graph.level[g]),"schedule");
                    int index=(t/slots-graph.first)*m*19*slots+t%slots;
                    addr.x[j]=index;
                    if(common==-1)common=index;
                    else if(common!=index)common=-2;
                    p.hit|=Mask(1<<j);
                }
                p.same=common;p.offset=_mm512_load_si512(addr.x);
            }
            Row won{};
            for(int j=0;j<slots;++j)won.x[j]=bias+scale*graph.award(min(m-1,slots*g+j),late);
            V leaf=_mm512_load_si512(won.x);
            local[0].base=leaf;
            for(int d=0;d<6;d++)local[0].one[d]=local[0].two[d]=local[0].three[d]=leaf;
        }
        Mask valid(const Turn &tr)const{
            const auto &r=tr.conflict;
            return liveB&~(collide[r[0]]|collide[r[1]]|collide[r[2]]|collide[r[3]]);
        }
        inline V eval(int a,const Turn &tr,V x,bool up)const{
            Block &own=local[a];
            own.base=x;
            V deferred[6][6];
            Total sum;
            for(int d=0;d<6;d++){
                Bundle best;
                auto &l=tr.play[d];
                for(int i=0;i<l.count;i++){
                    auto [u,q]=l.a[i];auto &p=plan[q];
                    if(!p.hit){
                        if(!p.blocked)best.template take<0>(local[u],all+u,p,d);
                        else best.template take<1>(local[u],all+u,p,d);
                    }else if(p.same>=0)best.template take<2>(local[u],all+u,p,d);
                    else best.template take<3>(local[u],all+u,p,d);
                }
                own.one[d]=extend(x,best.z);
                own.two[d]=extend(x,best.a[d]);
                own.three[d]=extend(x,best.b);
                sum.push(unpack(keep(x,best.c)));
                for(int e=0;e<d;e++){
                    V full=high(deferred[e][d],best.a[e]);
                    V single=blend(test(own.one[d],lit(tag)),own.one[e],own.one[d]);
                    V v=unpack(blend(test(full,lit(tag)),single,full));
                    sum.push(add(v,v));
                }
                for(int e=d+1;e<6;e++)deferred[d][e]=best.a[e];
            }
            return sum.price(up);
        }
    };
};
}
