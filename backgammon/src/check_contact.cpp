// Independent streaming verifier. Checker counts and occupancy masks, no
// solver transition tables. Examine all prefixes and both die orders.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t;
constexpr I scale=I(1)<<56;
struct Box {I lo,hi;};
static_assert(sizeof(Box)==16 && endian::native==endian::little);
struct Men {
    array<uint8_t,26> count{};
    uint32_t used=0; int slots=0;
    void put(int p) {++count[p];if(p) used|=1u<<p;}
    void pop(int p) {if(!--count[p]) used&=~(1u<<p);}
    int far() const {return bit_width(used)-1;}
    int index() const {
        // Colexicographic stars and bars. Pad leading zeroes to the specified count.
        int id=0,slot=slots;
        for(uint32_t u=used;u;) {
            int p=bit_width(u)-1;
            u^=1u<<p;
            for(int j=0;j<count[p];++j) {
                id+=slot==3?p*(p+1)*(p+2)/6:slot==2?p*(p+1)/2:p;
                --slot;
            }
        }
        return id;
    }
};
struct Audit {
    const vector<Box>& db;
    int m;
    int length,precedence;
    Box best;
    void visit(Men &x,Men &y,int d,int e,int remaining,int played,int first) {
        if(remaining && x.used) {
            const int high=x.far();
            uint32_t sources=x.count[25] ? 1u<<25 : x.used;
            while(sources) {
                int p=countr_zero(sources);
                sources &= sources-1;
                int q=p-d;
                if(q<=0) {
                    if(high>6 || (q<0 && high!=p)) continue;
                    q=0;
                } else if(y.count[25-q]>1) continue;
                bool hit=q && y.count[25-q];
                x.pop(p);x.put(q);
                if(hit) {y.pop(25-q);y.put(25);}
                visit(x,y,e,e,remaining-1,played+1,first);
                if(hit) {y.pop(25);y.put(25-q);}
                x.pop(q);x.put(p);
            }
        }
        int priority=played==1?first:0;
        if(played<length || (played==length && priority<precedence)) return;
        Box child;
        if(!x.used) {
            I loss= -scale*(y.count[0]?1:y.far()>=19?3:2);
            child={loss,loss};
        } else child=db[y.index()*m+x.index()];
        if(played!=length || priority!=precedence) {
            length=played;precedence=priority;best=child;
        } else {
            best.lo=min(best.lo,child.lo);
            best.hi=min(best.hi,child.hi);
        }
    }
    bool ok(Men x,Men y, Box v) {
        I lower=0,upper=0;
        for(int d=6;d>0;--d) for(int e=d;e>0;--e) {
            length=-1;precedence=0;
            visit(x,y,d,e,e==d?4:2,0,d);
            if(e!=d) visit(x,y,e,d,2,0,e);
            lower-=(d==e?1:2)*best.hi;
            upper-=(d==e?1:2)*best.lo;
        }
        return 36*v.lo<=lower && upper<=36*v.hi;
    }
};
int main(int argc,char **argv) try {
    if(argc!=3) throw invalid_argument("check_contact n raw");
    int n=stoi(argv[1]);
    if(n<1 || n>3) throw invalid_argument("n");
    int m=n==1?26:n==2?351:3276;
    vector<Men> side(m);
    vector<uint32_t> forbidden(m);
    int index=0;
    for(int x=0;x<26;++x) for(int y=0;y<=(n>1?x:0);++y)
        for(int z=0;z<=(n>2?y:0);++z) {
            Men &s=side[index]; s.slots=n;
            s.put(x); if(n>1)s.put(y);if(n>2)s.put(z);
            if(s.index()!=index) throw logic_error("rank");
            for(int p=1;p<=24;++p) if(s.count[p]) forbidden[index]|=1u<<(25-p);
            ++index;
        }
    if(index!=m) throw logic_error("enumeration");
    vector<Box> db(m*m);
    ifstream file(argv[2],ios::binary);
    if(!file.read(reinterpret_cast<char*>(db.data()),db.size()*sizeof(Box))||file.peek()!=EOF)
        throw runtime_error("length");
    for(Box b:db) if(b.lo< -3*scale || b.lo>b.hi || b.hi>3*scale) throw runtime_error("range");
    I gap=0,live=0,errors=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(max:gap) reduction(+:live,errors)
    for(int a=1;a<m;++a) {
        Audit verifier{db,m,0,0,{}};
        for(int b=1;b<m;++b) if(!(forbidden[a]&side[b].used)) {
            auto v=db[a*m+b];
            ++live;
            gap=max(gap,v.hi-v.lo);
            errors+=!verifier.ok(side[a],side[b],v);
        }
    }
    cout<<"live="<<live<<" maxWidth="<<gap<<"/"<<scale<<" errors="<<errors<<'\n';
    if(live!=(n==1?601:n==2?106552:7953353) || errors) throw runtime_error("invalid certificate");
} catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
