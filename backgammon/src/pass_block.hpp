#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>

// A frozen two-orientation block. Left endpoints round towards +infinity,
// right endpoints towards -infinity, each in its own roller's signs.
// Values are in units of 1/S before and after a call.
namespace passblock {
using I = std::int64_t;
using W = __int128_t;
using Row = std::array<I,4>; // A, B, ordinary center, Jacoby center
using Block = std::array<Row,2>;
struct Input {
    Row sum{}; // weighted numerator on nonempty rolls only
    int k=0;   // number of ordered empty rolls
};
struct Rat {
    W n;
    I d;
    bool operator<(Rat x) const {return n*x.d < x.n*d;}
    I round(bool up) const {
        return I((n+(up ? (n>0 ? d-1 : 0) : (n<0 ? 1-d : 0)))/d);
    }
};
using Exact = std::array<std::array<Rat,4>,2>;

inline void validate(I unit,int d,const Input& a,const Input& b){
    if(unit<=0||unit>(I{1}<<56)||d<=0||d>36||a.k<0||a.k>d||b.k<0||b.k>d||a.k*b.k==d*d)
        throw std::invalid_argument("invalid or locked block");
    for(const auto* side:{&a,&b}) for(I z:side->sum){
        W cap=3*W(unit)*(d-side->k);
        if(z < -cap||z > cap)throw std::invalid_argument("invalid moved contribution");
    }
}

// D <= 36, S <= 2^56, |sum| <= 3 S (D-k). Denominators are
// at most D^6. Intermediate cross products fit in signed 128 bits.
inline Exact solve(I unit,int d,const Input& a,const Input& b){
    validate(unit,d,a,b);
    const int k=a.k,l=b.k;
    const int den=d*d-k*l, slopeGap=d*d-4*k*l;
    const Rat pass{unit,1};
    auto roll=[d](const Input& in,int r,Rat opp)->Rat{
        return {W(in.sum[r])*opp.d-in.k*opp.n,d*opp.d};
    };
    auto offer=[pass](Rat x){return std::min(pass,Rat{2*x.n,x.d});};
    auto stale=[d,den](const Input& u,const Input& v,int r,int t)->Rat{
        return {W(d)*u.sum[r]-W(u.k)*v.sum[t],den};
    };
    const Rat u=stale(a,b,1,0), v=stale(b,a,1,0);
    auto f=[&](Rat y){return std::max(u,offer(roll(a,0,y)));};
    const Rat lo=f(std::max(v,pass)), hi=f(v);
    const W bias=2*W(d)*a.sum[0]-4*W(k)*b.sum[0];
    const Rat X=slopeGap>0 ? std::max(lo,std::min(hi,Rat{bias,slopeGap}))
                           : (slopeGap*hi.n<=bias*hi.d ? hi : lo);
    const Rat B=roll(b,0,X), Y=std::max(v,offer(B)), A=roll(a,0,Y);
    Exact z{};
    z[0][0]=A;z[0][1]=X;z[1][0]=B;z[1][1]=Y;
    const Rat s=offer(A),t=offer(B);
    for(int r=2;r<4;r++){
        z[0][r]=std::max(s,std::min(stale(a,b,r,r),roll(a,r,t)));
        z[1][r]=std::max(t,std::min(stale(b,a,r,r),roll(b,r,s)));
    }
    return z;
}

// One step of the directed integer Bellman map with fixed moved terms.
// Round the roll value before computing the doubling option.
inline Row once(I unit,int d,const Input& u,const Row& opp,bool up){
    Row out{};
    for(int r=0;r<4;r++){
        int rev=r<2 ? 1-r : r;
        out[r]=Rat{W(u.sum[r])-u.k*W(opp[rev]),d}.round(up);
        if(r)out[r]=std::max(out[r],std::min(unit,2*out[0]));
    }
    return out;
}

inline Block tight(I unit,int d,const Input& a,const Input& b,unsigned& rounds){
    // The common no-pass case avoids wide rational arithmetic.
    rounds=0;
    if(!a.k&&!b.k)return {once(unit,d,a,{},true),once(unit,d,b,{},false)};
    const Exact exact=solve(unit,d,a,b);
    Block z{};
    for(int i=0;i<2;i++)for(int r=0;r<4;r++)z[i][r]=exact[i][r].round(i==0);
    // Restore the directed inequalities after rounding. Every iterate
    // increases in permanent player 0 signs. Abort if the budget is exceeded.
    for(;;){
        Block w{once(unit,d,a,z[1],true),once(unit,d,b,z[0],false)};
        if(w==z)return z;
        for(int r=0;r<4;r++)
            if(w[0][r]<z[0][r]||w[1][r]>z[1][r]||w[0][r]>3*unit||w[1][r]<-3*unit)
                throw std::logic_error("directed correction");
        if(++rounds>4096)throw std::runtime_error("local integer iteration limit");
        z=w;
    }
}
} // namespace passblock
