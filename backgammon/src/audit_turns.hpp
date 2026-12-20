#pragma once
#include "check_men.hpp"
#include <algorithm>
#include <stdexcept>
#include <vector>

// Independent count-vector enumeration for n in 1..3. Does not call the
// solver's precomputed masks, tables, rank function or move generator.
namespace independent {
struct Walker {
    int m;
    // Four single moves with at most three sources, or two die orders
    // with at most two successive three-source moves.
    struct Turns {
        int ends[81];
        int count=0,best=-1;
    };
    void walk(Turns &z,Men &a,Men &b,int first,int d,int e,int left,int used) const {
        bool moved=false;
        if(left && a.used) {
            uint32_t moves=a.count[25]?1u<<25:a.used;
            while(moves) {
                int src=countr_zero(moves);
                moves&=moves-1;
                int q=max(0,src-d);
                if(!q && (a.far()>6 || (d>src && a.far()!=src))) continue;
                if(q && b.count[25-q]>=2) continue;
                moved=true;
                a.pop(src); a.put(q);
                bool hit=q && b.count[25-q];
                if(hit){b.pop(25-q);b.put(25);}
                walk(z,a,b,first,e,e,left-1,used+1);
                if(hit){b.pop(25);b.put(25-q);}
                a.pop(q);a.put(src);
            }
        }
        if(moved) return;
        int quality=used*10+(used==1?first:0);
        if(quality<z.best) return;
        if(quality>z.best){z.best=quality;z.count=0;}
        int id=a.used?b.index()*m+a.index():(b.count[0]?0:(b.far()>=19?2:1));
        if(z.count>=81)throw logic_error("trace bound");
        z.ends[z.count++]=id;
    }
    Turns legal(Men &a,Men &b,int d,int e) const {
        Turns t;
        walk(t,a,b,d,d,e,d==e?4:2,0);
        if(d!=e) walk(t,a,b,e,e,d,2,0);
        if(!t.count)throw logic_error("no play");
        return t;
    }
};
inline vector<Men> sides(int n) {
    if(n<1||n>3)throw invalid_argument("men");
    int m=n==1?26:n==2?351:3276;
    vector<Men> out(m);
    for(int k=0;k<=25;k++) for(int j=0;j<=(n>=2?k:0);j++)
        for(int i=0;i<=(n==3?j:0);i++) {
            Men x;x.slots=n;
            x.put(k); if(n>=2)x.put(j);if(n==3)x.put(i);
            out.at(x.index())=x;
        }
    for(int i=0;i<m;i++) if(out[i].index()!=i)throw logic_error("missing side");
    return out;
}
inline uint32_t mirror(Men a) {
    uint32_t enemy=0;
    for(int p=1;p<25;p++) if(a.count[p]) enemy|=1u<<(25-p);
    return enemy;
}
} // namespace independent
