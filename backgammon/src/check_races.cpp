// Check the 3-left race matrix with 256-bit integer identities. No division
// except exact halving of S. All chance weights are enumerated in both orders.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
void need(bool b){if(!b) throw runtime_error("certificate failure");}
struct U {
    array<uint64_t,4> a{}; // little endian
    bool operator==(const U&) const=default;
    bool operator<(const U& o) const {
        for(int i=3;i>=0;--i) if(a[i]!=o.a[i]) return a[i]<o.a[i];
        return false;
    }
    U& add(const U& o,unsigned k=1) {
        __uint128_t r=0;
        for(int i=0;i<=3;++i) {
            r+=__uint128_t(o.a[i])*k+a[i];
            a[i]=r;r>>=64;
        }
        need(!r);return *this;
    }
    U times(unsigned k) const { U u;u.add(*this,k);return u; }
};
using Side=array<int,3>;
using Row=array<U,4>;

int rankSide(Side x) {
    sort(x.begin(),x.end());
    return x[0]+x[1]*(x[1]+1)/2+x[2]*(x[2]+1)*(x[2]+2)/6;
}
struct Plays {
    int len=-1,high=-1;
    set<int> ends;
    void extend(Side x,int d,int e,int left,int used,int first) {
        if(left && x[2]) {
            bool found=false;
            for(int i=0;i<3;++i) {
                if(!x[i] || (i>0 && x[i]==x[i-1])) continue;
                int p=x[i];
                if(p<=d && (x[2]>6 || (p<d && x[2]!=p))) continue;
                Side t=x;
                t[i]=max(0,p-d);sort(t.begin(),t.end());
                found=true;
                extend(t,e,e,left-1,used+1,first);
            }
            need(found);
            return;
        }
        int priority=used==1?first:0;
        if(pair(used,priority)<pair(len,high)) return;
        if(pair(used,priority)>pair(len,high)) {
            len=used;high=priority;ends.clear();
        }
        ends.insert(rankSide(x));
    }
};

int main(int argc,char **argv) try {
    if(argc!=2) throw invalid_argument("check_races file");
    static_assert(endian::native==endian::little);
    U S{{1}},half{{18}};
    for(int i=0;i<37;++i) S=S.times(36);
    for(int i=1;i<37;++i) half=half.times(36);
    vector<Side> sides;
    for(int k=0;k<=23;++k) for(int j=0;j<=k;++j) for(int i=0;i<=j;++i)
        sides.push_back({i,j,k});
    need(sides.size()==2600);
    vector<vector<Row>> v(sides.size());
    ifstream f(argv[1],ios::binary);
    size_t pairs=0;
    for(size_t i=1;i<sides.size();++i) {
        need(rankSide(sides[i])==int(i));
        v[i].push_back({});
        for(size_t j=1;j<sides.size() && sides[i][2]+sides[j][2]<=24;++j) {
            Row r{};
            for(U &z:r) {need(bool(f.read(reinterpret_cast<char*>(z.a.data()),24)));need(!(S<z));}
            v[i].push_back(r);
            ++pairs;
        }
    }
    need(f.peek()==EOF && pairs==587926);
    U target=S.times(36);
    // Instead of subtracting, write R + sum opp = 36S, all in grid units.
    // Compare V to max(R, D) by inequalities plus one tight equality.
    for(size_t i=1;i<sides.size();++i) {
        vector<vector<int>> moves;
        for(int d=1;d<=6;++d) for(int e=1;e<=6;++e) {
            Plays p;
            p.extend(sides[i],d,e,d==e?4:2,0,d);
            if(d!=e) p.extend(sides[i],e,d,2,0,e);
            need(!p.ends.empty() && *p.ends.rbegin()<int(i));
            moves.emplace_back(p.ends.begin(),p.ends.end());
        }
        for(size_t j=1;j<v[i].size();++j) {
            const auto &a=v[i][j];
            Row sum{};
            for(auto &dest:moves) {
                Row low=v[j].at(dest.front());
                for(size_t k=1;k<dest.size();++k) {
                    const auto &t=v[j].at(dest[k]);
                    for(int l=0;l<4;++l) if(t[l]<low[l]) low[l]=t[l];
                }
                for(int l=0;l<4;++l) sum[l].add(low[l]);
            }
            need(a[0].times(36).add(sum[0])==target);
            need(a[1].times(36).add(sum[3])==target);
            // For center or owned, V>=R and V>=min(S,2*R_opp-S/2).
            for(int l:{2,3}) {
                U roll=a[l].times(36).add(sum[l==2?2:1]);
                U offer=min(U(S).add(half),a[1].times(2));
                U shifted=U(a[l]).add(half);
                need(!(roll<target) && !(shifted<offer));
                need(roll==target || shifted==offer);
            }
        }
    }
    cout<<"verified "<<pairs<<" pairs, "<<4*pairs<<" exact values\n";
} catch(const exception &e) {cerr<<e.what()<<'\n';return 1;}
