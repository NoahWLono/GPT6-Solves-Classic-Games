// A perfect index on live unlocked placements, in roller-relative coordinates.
// Only the n=15 layer needs 65 bits. Do not truncate the result to uint64_t.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <iterator>
#include <vector>

namespace doublesix {
using Index=__uint128_t;
using Counts=std::array<uint8_t,26>; // 0 off, 1..24 own distances, 25 bar
using Placement=std::array<Counts,2>;
class StaticRank{
    struct State{int x,y;bool shut,waiting;};
    struct Branch{Index first;int a,b;};
    struct Block{Index size=0;std::vector<Branch> branches;};
    int n,w;
    bool after;
    std::vector<Block> blocks;
    static int width(int count){
        if(count<1||count>15)throw std::invalid_argument("need 1..15 men");
        return count+1;
    }
    int id(int p,State s)const{return (((p*w+s.x)*w+s.y)*2+s.shut)*(1+after)+s.waiting;}
    const Block& at(int p,State s)const{return blocks[id(p,s)];}
    State root()const{return {n,n,true,after};}
    static State cut(int p,State s,int a,int b){
        return {s.x-a,s.y-b,s.shut&&(p>6||a>=2)&&(p<19||b>=2),
                s.waiting&&(p>6||(a<2&&!b))};
    }
    // A block has a child at each possible allocation of this point.
    // Empty branches are retained so rank() has a direct address.
    void fill(int p,State s){
        auto& f=blocks[id(p,s)];
        if(!p){
            for(int a=s.x==n;a<=s.x;a++)
                for(int b=s.y==n;b<=s.y;b++)
                    if(!(a&&b&&s.shut)&&!(b&&s.waiting))f.branches.push_back({f.size++,a,b});
        }else{
            auto add=[&](int a,int b){
                f.branches.push_back({f.size,a,b});
                f.size+=at(p-1,cut(p,s,a,b)).size;
            };
            f.branches.reserve(1+s.x+s.y);
            for(int a=0;a<=s.x;a++)add(a,0);
            for(int b=1;b<=s.y;b++)add(0,b);
        }
    }
public:
    explicit StaticRank(int men=15,bool lastTurn=false):
        n(men),w(width(n)),after(lastTurn),blocks(25*w*w*2*(1+after)){
        for(int p=0;p<=24;p++)for(int x=0;x<w;x++)
            for(int y=0;y<w;y++)for(bool shut:{false,true}){
                fill(p,{x,y,shut,false});
                if(after)fill(p,{x,y,shut,true});
            }
    }
    Index size()const{return at(24,root()).size;}
    Index rank(const Placement& b)const{
        auto s=root();
        Index pos=0;
        for(int p=24;p;p--){
            int a=b[0][p],d=b[1][25-p];
            if(a>s.x||d>s.y||(a&&d))throw std::invalid_argument("invalid point");
            pos+=at(p,s).branches[d?s.x+d:a].first;
            s=cut(p,s,a,d);
        }
        if(b[0][0]+b[0][25]==s.x&&b[1][0]+b[1][25]==s.y)
            for(auto e:at(0,s).branches)
                if(e.a==b[0][25]&&e.b==b[1][25])return pos+e.first;
        throw std::invalid_argument("invalid, terminal or locked");
    }
    uint64_t rank64(const Placement& b)const{
        if(!after||size()>(Index(1)<<64))throw std::logic_error("need last-turn mode");
        return static_cast<uint64_t>(rank(b));
    }
    Placement unrank(Index pos)const{
        if(pos>=size())throw std::out_of_range("placement index");
        Placement b{};
        auto s=root();
        for(int p=24;p;p--){
            const auto& l=at(p,s).branches;
            const auto& e=*std::prev(std::upper_bound(l.begin(),l.end(),pos,
                    [](Index i,const Branch& step){return i<step.first;}));
            pos-=e.first;
            b[0][p]=e.a;b[1][25-p]=e.b;
            s=cut(p,s,e.a,e.b);
        }
        const auto& t=at(0,s).branches.at(static_cast<size_t>(pos));
        b[0][25]=t.a;b[1][25]=t.b;
        b[0][0]=s.x-t.a;b[1][0]=s.y-t.b;
        return b;
    }
};
}
