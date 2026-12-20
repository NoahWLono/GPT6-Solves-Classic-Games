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
template<class T,bool sparse=false> struct Ops {
    static constexpr bool wide=sizeof(T)==8;
    static constexpr int slots=64/sizeof(T);
    using Mask=conditional_t<wide,__mmask8,__mmask16>;
    static constexpr T tag=T(1)<<(sizeof(T)*8-2),payload=tag-1;
    struct alignas(64) Row{T x[slots];};
    struct Repeat{V two,three;};
    struct Block{V base,one[6];Repeat more[6];};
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
    // Choices for the nine fields of one possible checker step.
    // The indices first and second are displacements in entire Blocks.
    // The gather fallback uses signed displacements in individual T words.
    enum Mode { direct, masked, broadcast, gather, permute, permute2, hits, hits2 };
    struct Fetch{
        Mask hit=0,blocked=0;
        int same=-1;
        int first=-1,second=-1;
        V offset{};
        template<Mode type,class Field>
        inline __attribute__((always_inline)) V get(const Block &src,const Block *bar,Field field)const{
            V x=field(src);
            if constexpr(type==direct)return x;
            if constexpr(type==broadcast){
                T word;
                auto bytes=reinterpret_cast<const unsigned char*>(&field(bar[first]));
                memcpy(&word,bytes+Size(same%slots)*sizeof(T),sizeof(T));
                x=blend(hit,x,lit(word));
            }
            if constexpr(type>=permute){
                V a=field(bar[first]);
                if constexpr(type==permute2||type==hits2){
                    V b=field(bar[second]);
                    if constexpr(wide)a=_mm512_permutex2var_epi64(a,offset,b);
                    else a=_mm512_permutex2var_epi32(a,offset,b);
                }else{
                    if constexpr(wide)a=_mm512_permutexvar_epi64(offset,a);
                    else a=_mm512_permutexvar_epi32(offset,a);
                }
                if constexpr(type>=hits)return a;
                x=blend(hit,x,a);
            }
            if constexpr(type==gather){
                const V *base=&field(*bar);
                if constexpr(wide)x=_mm512_mask_i64gather_epi64(x,hit,offset,base,8);
                else x=_mm512_mask_i32gather_epi32(x,hit,offset,base,4);
            }
            return blend(blocked,x,lit(0));
        }
    };
    struct Bundle{
        V z=_mm512_setzero_si512();
        V a[6]={},b=_mm512_setzero_si512(),c=_mm512_setzero_si512();
        template<Mode type>
        inline __attribute__((always_inline)) void take(const Block &src,const Block* bybar,
                                                        const Fetch &f,int d){
            z=high(z,f.template get<type>(src,bybar,[=](const Block &u)->const V&{return u.base;}));
            #pragma GCC unroll 6
            for(int e=0;e<6;++e)
                a[e]=high(a[e],f.template get<type>(src,bybar,[=](const Block &u)->const V&{return u.one[e];}));
            b=high(b,f.template get<type>(src,bybar,[=](const Block &u)->const V&{return u.more[d].two;}));
            c=high(c,f.template get<type>(src,bybar,[=](const Block &u)->const V&{return u.more[d].three;}));
        }
    };
    struct Kernel{
        Fetch plan[25]{};
        Mask collide[25]={};
        Mask liveB=0;
        Block *all,*local;
        const U *directory=nullptr;

        // Translate once per step, before reading any of the nine fields.
        // Block zero is a permanently zeroed sentinel for inactive lanes.
        inline Fetch remap(Fetch p,int u)const{
            if(p.first>=0){
                p.first=directory[u+p.first];
                if(p.second>=0)p.second=directory[u+p.second];
            }else{
                Row v;
                _mm512_store_si512(v.x,p.offset);
                for(unsigned h=p.hit;h;h&=h-1){
                    int j=countr_zero(h);
                    U scalar=U(v.x[j]);
                    v.x[j]=directory[u+scalar/(19*slots)]*(19*slots)+scalar%slots;
                }
                p.offset=_mm512_load_si512(v.x);
            }
            return p;
        }
        Kernel(const Domain &graph,int g,bool late,T bias,T scale,Block *base,Block *work)
            :all(base),local(work){
            int m=graph.m;
            for(int q=0;q<=24;++q){
                Row addr{};
                auto &p=plan[q];
                int common=-1;
                int left=-1,right=-1;
                bool many=false;
                Row perm{};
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
                    int base=(t/slots-graph.first)*m;
                    if(left==-1)left=base;
                    if(base!=left&&right==-1)right=base;
                    if(base!=left&&base!=right)many=true;
                    perm.x[j]=index%slots+(base!=left)*slots;
                    if(common==-1)common=index;
                    else if(common!=index)common=-2;
                    p.hit|=Mask(1<<j);
                }
                p.same=common;
                if(many)p.offset=_mm512_load_si512(addr.x);
                else{
                    p.offset=_mm512_load_si512(perm.x);
                    p.first=left;p.second=right;
                }
            }
            Row won{};
            for(int j=0;j<slots;++j)won.x[j]=bias+scale*graph.award(min(m-1,slots*g+j),late);
            V leaf=_mm512_load_si512(won.x);
            local[0].base=leaf;
            for(int d=0;d<6;d++)local[0].one[d]=local[0].more[d].two=local[0].more[d].three=leaf;
        }
        Mask valid(const Turn &tr)const{
            const auto &r=tr.conflict;
            return liveB&~(collide[r[0]]|collide[r[1]]|collide[r[2]]|collide[r[3]]);
        }
        inline V eval(int a,const Turn &tr,V x,bool up,Mask live)const{
            Block &own=local[a];
            own.base=x;
            V deferred[6][6];
            Total sum;
            for(int d=0;d<6;d++){
                Bundle best;
                auto &l=tr.play[d];
                for(int i=0;i<l.count;i++){
                    auto [u,q]=l.a[i];auto &p=plan[q];
                    // Only valid input pairs can reach a later decision.
                    // A hit changes the opposing side, while a free landing
                    // leaves it in the same lane. A block contributes zero.
                    if(!(p.hit&live)){
                        if(!(p.blocked&live))best.template take<direct>(local[u],all,p,d);
                        else if((live&~p.blocked)!=0)best.template take<masked>(local[u],all,p,d);
                        continue;
                    }
                    auto addHit=[&](const Block *bar,const Fetch &z){
                        if((z.hit&live)==live&&z.same<0&&z.first>=0){
                            if(z.second>=0)best.template take<hits2>(local[u],bar,z,d);
                            else best.template take<hits>(local[u],bar,z,d);
                        }else if(z.same>=0)best.template take<broadcast>(local[u],bar,z,d);
                        else if(z.second>=0)best.template take<permute2>(local[u],bar,z,d);
                        else if(z.first>=0)best.template take<permute>(local[u],bar,z,d);
                        else best.template take<gather>(local[u],bar,z,d);
                    };
                    if constexpr(sparse){
#ifdef DOUBLE_SIX_CHECK_HITS
                        // Check the directory for every actual hit,
                        // excluding impossible lanes and blocked moves.
                        for(unsigned bits=p.hit&live;bits;bits&=bits-1){
                            int j=countr_zero(bits);
                            Row data;
                            _mm512_store_si512(data.x,p.offset);
                            U group=p.first<0?U(data.x[j])/(19*slots):
                                (data.x[j]>=slots?U(p.second):U(p.first));
                            insist(directory[group+u]!=0,"missing live hit target");
                        }
#endif
                        addHit(all,remap(p,u));
                    }
                    else addHit(all+u,p);
                }
                own.one[d]=extend(x,best.z);
                own.more[d].two=extend(x,best.a[d]);
                own.more[d].three=extend(x,best.b);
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
