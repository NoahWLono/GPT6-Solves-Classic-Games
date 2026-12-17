// English draughts board-only baseline: draws are infinite-play draws.
// WCDF draw claims and match administration are NOT modeled here.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <fstream>
#include <iostream>
#include <queue>
#include <tuple>
#include <iterator>
#include <memory>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

namespace {
enum : uint8_t { E, R, RK, W, WK };
using Board = std::array<uint8_t, 32>;
using Key = uint64_t; // seven bits per occupied square plus sentinel and turn
using Id = uint32_t;
int side(int p) { return p >= W; }
bool king(int p) { return p == RK || p == WK; }
int row(int sq) { return sq / 4; }
int col(int sq) { return (sq % 4) * 2 + ((row(sq) + 1) % 2); }
int square(int r, int c) { return r < 0 || r >= 8 || c < 0 || c >= 8 ? -1 : r*4+c/2; }
bool crowns(int p, int sq) { return (p == R && row(sq) == 7) || (p == W && row(sq) == 0); }
Key pack(const Board& b, int player) {
    Key key = 0;
    for (unsigned i = 0; i < b.size(); ++i)
        if (b[i]) key = (key << 7U) | (i << 2U) | (b[i]-1U);
    // Sentinel preserves square 0 / red man when it is the first piece.
    auto n = std::count_if(b.begin(), b.end(), [](int p){ return p!=E; });
    key |= Key{1} << (7*n);
    return (key << 1U) | static_cast<Key>(player);
}
Board unpack(Key key) {
    Board b{};
    for(key >>= 1U; key > 1; key >>= 7U) b[(key>>2U)&31U] = (key&3U)+1U;
    return b;
}
void jumps(Board& b, int sq, bool jumped, std::vector<Key>& out) {
    int p = b[sq], player = side(p);
    bool extended = false;
    for(int dr : {-1,1}) for(int dc : {-1,1}) {
        if (!king(p) && dr != (player ? -1 : 1)) continue;
        int r = row(sq), c = col(sq);
        int over = square(r+dr,c+dc), to = square(r+2*dr,c+2*dc);
        if (to < 0 || over < 0 || b[to] || !b[over] || side(b[over])==player) continue;
        auto captured = b[over];
        extended = true;
        b[sq] = E; b[over] = E;
        if (crowns(p,to)) {
            b[to] = p+1;
            out.push_back(pack(b,1-player)); // promotion ends this turn
        } else {
            b[to] = p;
            jumps(b,to,true,out);
        }
        b[to] = E; b[over] = captured; b[sq] = p;
    }
    if (jumped && !extended) out.push_back(pack(b,1-player));
}
struct Moves { std::vector<Key> next; char terminal = '?'; };
Moves moves(Key key) {
    Board b = unpack(key);
    int player = key&1U;
    bool own = false, opp = false;
    Moves m;
    for(int p : b) if (p) (side(p)==player ? own : opp) = true;
    if (!own || !opp) { m.terminal = own ? 'W' : 'L'; return m; }
    for(int i=0;i<32;++i) if (b[i] && side(b[i])==player) jumps(b,i,false,m.next);
    if (m.next.empty()) {
        for(int i=0;i<32;++i) {
            int p=b[i];
            if (!p || side(p)!=player) continue;
            for(int dr : {-1,1}) for(int dc : {-1,1}) {
                if (!king(p) && dr!=(player ? -1 : 1)) continue;
                int to=square(row(i)+dr,col(i)+dc);
                if(to<0 || b[to]) continue;
                b[i]=E; b[to]=p+crowns(p,to);
                m.next.push_back(pack(b,1-player));
                b[i]=p; b[to]=E;
            }
        }
    }
    if(m.next.empty()) m.terminal='L';
    std::sort(m.next.begin(),m.next.end());
    m.next.erase(std::unique(m.next.begin(),m.next.end()),m.next.end());
    return m;
}
void insist(bool condition,const char* msg) { if(!condition) throw std::runtime_error(msg); }
void test_rules() {
    // Only the capturing piece can move. Promotion stops the sequence even
    // though the newly made king would otherwise have a backward capture.
    Board b{};
    b[square(5,0)]=R; b[square(6,1)]=W; b[square(6,3)]=W;
    auto m=moves(pack(b,0));
    insist(m.next.size()==1,"capture/promotion does not have exactly one successor");
    auto n=unpack(m.next.at(0));
    insist(n[square(7,2)]==RK && n[square(6,1)]==E && n[square(6,3)]==W,"promotion must stop");
    b={}; b[square(1,0)]=R; b[square(2,1)]=W; b[square(4,3)]=W;
    m=moves(pack(b,0)); n=unpack(m.next.at(0));
    insist(m.next.size()==1 && n[square(5,4)]==R && n[square(2,1)]==E && n[square(4,3)]==E,"multi-jump must continue");
    b={}; b[square(3,0)]=R; b[square(2,1)]=W;
    m=moves(pack(b,0));
    insist(m.next.size()==1 && unpack(m.next.at(0))[square(2,1)]==W,"men must not capture backward");
}
struct Result { char label='D'; unsigned rank=0; };
struct Row { Key key; uint32_t data; };
enum class Format { four, kings, mixed, whiteMixed, twoMan, sameMen, multiMen, promotion, witness, sixKings };
uint32_t get32(const unsigned char* v) {
    return uint32_t(v[0]) | uint32_t(v[1])<<8U | uint32_t(v[2])<<16U | uint32_t(v[3])<<24U;
}
bool formatMatches(Format f, uint32_t magic, uint32_t mat) {
    if(f==Format::witness)
        return formatMatches(Format::promotion,magic,mat) || formatMatches(Format::mixed,magic,mat) ||
               formatMatches(Format::whiteMixed,magic,mat);
    if(f==Format::promotion)
        return formatMatches(Format::twoMan,magic,mat) || formatMatches(Format::sameMen,magic,mat) ||
               formatMatches(Format::multiMen,magic,mat);
    return f==Format::sixKings ? magic==0x30314b43U && (mat==1U || mat==5U) :
           f==Format::multiMen ? magic==0x394b4843U && mat<4096U :
           f==Format::four ? magic==0x314b4843U && mat==4U :
           f==Format::kings ? magic==0x324b4843U && mat==5U :
           f==Format::sameMen ? magic==0x384b4843U && mat>=16U && mat<=36U :
           f==Format::twoMan ? magic==0x374b4843U && mat<=3U :
           f==Format::whiteMixed ? magic==0x364b4843U && mat<=3U :
           (magic==0x334b4843U && mat==5U) || (magic==0x354b4843U && mat>=1U && mat<=3U);
}
struct Mapping {
    const unsigned char* bytes=nullptr;
    size_t size=0;
    explicit Mapping(const char* path) {
        const int fd=open(path,O_RDONLY|O_CLOEXEC);
        insist(fd>=0,"cannot open dependency certificate");
        struct stat st{};
        if(fstat(fd,&st)!=0 || !S_ISREG(st.st_mode) || st.st_size<8) {
            close(fd);
            throw std::runtime_error("invalid dependency file");
        }
        size=static_cast<size_t>(st.st_size);
        void* mapped=mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fd,0);
        close(fd);
        insist(mapped!=MAP_FAILED,"cannot map dependency certificate");
        bytes=static_cast<const unsigned char*>(mapped);
    }
    ~Mapping() { if(bytes) munmap(const_cast<unsigned char*>(bytes),size); }
    Mapping(const Mapping&)=delete;
    Mapping& operator=(const Mapping&)=delete;
};
struct Import {
    Mapping source;
    bool indexed;
    size_t n=0;
    std::vector<Row> rows;
    explicit Import(const char* path,Format f)
        :source(path),indexed(get32(source.bytes)==0x58494843U) {
        const auto* b=source.bytes;
        if(indexed) {
            insist(source.size>=12 && (source.size-12)%12==0,"invalid CHIX index length");
            insist(formatMatches(f,get32(b+4),get32(b+8)),"wrong indexed dependency kind");
            n=(source.size-12)/12;
            Key prev=0;
            for(size_t i=0;i<n;++i) {
                const auto r=row(i);
                insist(r.key>prev && (r.data&3U)!=3U,"duplicate, unsorted or invalid CHIX entry");
                prev=r.key;
            }
        } else {
            const bool wide=f!=Format::four;
            const size_t width=wide?12:8;
            insist((source.size-8)%width==0,"invalid dependency length");
            insist(formatMatches(f,get32(b),get32(b+4)),"wrong dependency kind");
            n=(source.size-8)/width;
            rows.reserve(n);
            for(size_t i=8;i<source.size;i+=width) {
                Key k=get32(b+i);
                if(wide) k|=Key{get32(b+i+4)}<<32U;
                const uint32_t data=get32(b+i+width-4);
                insist((data&3U)!=3U,"bad dependency label");
                rows.push_back({k,data});
            }
            std::sort(rows.begin(),rows.end(),[](const Row& a,const Row& b){return a.key<b.key;});
            insist(std::adjacent_find(rows.begin(),rows.end(),[](const Row& a,const Row& b){
                return a.key==b.key;
            })==rows.end(),"duplicate dependency key");
        }
    }
    Row row(size_t i) const {
        if(!indexed) return rows[i];
        const auto* p=source.bytes+12+12*i;
        return {Key{get32(p)} | Key{get32(p+4)}<<32U,get32(p+8)};
    }
    Result at(Key k) const {
        size_t a=0,b=n;
        while(a<b) {
            const size_t m=a+(b-a)/2;
            if(row(m).key<k) a=m+1;
            else b=m;
        }
        insist(a<n,"missing dependency position");
        const auto r=row(a);
        insist(r.key==k,"missing dependency position");
        return {"DWL"[r.data&3U],r.data>>2U};
    }
};

template<class Boundary>
int solve_slice(const std::vector<Key>& keys,const std::unordered_map<Key,Id>& ids,
                Boundary boundary,const char* out,const char* magic,uint32_t mode) {
    using Event=std::tuple<unsigned,Id,char>;
    std::priority_queue<Event,std::vector<Event>,std::greater<Event>> ready;
    std::vector<std::vector<Id>> precursors(keys.size());
    std::vector<Result> table(keys.size());
    std::vector<unsigned> remaining(keys.size()),lossRank(keys.size());
    std::vector<bool> fixed(keys.size(),false);
    uint64_t cross=0,edges=0;
    for(Id i=0;i<keys.size();++i) {
        auto m=moves(keys[i]);
        if(m.terminal!='?') { ready.emplace(0,i,m.terminal); continue; }
        remaining[i]=m.next.size();
        edges+=m.next.size();
        unsigned immediate=UINT32_MAX;
        for(Key t:m.next) {
            auto j=ids.find(t);
            if(j!=ids.end()) { precursors[j->second].push_back(i); continue; }
            ++cross;
            const auto r=boundary(t);
            if(r.label=='W') { --remaining[i]; lossRank[i]=std::max(lossRank[i],r.rank+1); }
            if(r.label=='L') immediate=std::min(immediate,r.rank+1);
        }
        if(immediate!=UINT32_MAX) ready.emplace(immediate,i,'W');
        if(remaining[i]==0) ready.emplace(lossRank[i],i,'L');
    }
    while(!ready.empty()) {
        auto [rank,i,v]=ready.top();ready.pop();
        if(fixed[i]) continue;
        fixed[i]=true; table[i]={v,rank};
        for(Id j:precursors[i]) if(!fixed[j]) {
            if(v=='L') ready.emplace(rank+1,j,'W');
            else {
                lossRank[j]=std::max(lossRank[j],rank+1);
                if(--remaining[j]==0) ready.emplace(lossRank[j],j,'L');
            }
        }
    }
    std::array<uint64_t,3> totals{};
    unsigned maxRank=0;
    for(Id i=0;i<keys.size();++i) {
        auto m=moves(keys[i]);
        auto r=table[i];
        totals[r.label=='W' ? 0 : r.label=='L' ? 1 : 2]++;
        maxRank=std::max(maxRank,r.rank);
        if(m.terminal!='?') {
            insist(r.label==m.terminal && r.rank==0,"wrong slice terminal");
            continue;
        }
        bool aLoss=false,aDraw=false,allWin=true;
        unsigned shortest=UINT32_MAX,longest=0;
        for(Key t:m.next) {
            auto j=ids.find(t);
            Result child=j==ids.end() ? boundary(t) : table[j->second];
            aLoss|=child.label=='L'; aDraw|=child.label=='D'; allWin&=child.label=='W';
            if(child.label=='L') shortest=std::min(shortest,child.rank+1);
            if(child.label=='W') longest=std::max(longest,child.rank+1);
        }
        insist(r.label=='W' ? aLoss && r.rank==shortest :
               r.label=='L' ? allWin && r.rank==longest : !aLoss && aDraw,
               "invalid stitched slice rank or draw condition");
    }
    if(out) {
        std::ofstream file(out,std::ios::binary|std::ios::trunc);
        insist(file.is_open(),"could not open stitched certificate output");
        auto u32=[&](uint32_t x) {
            for(unsigned i=0;i<4;++i) file.put(static_cast<char>((x>>(8*i))&255U));
        };
        file.write(magic,4); u32(mode);
        for(Id i=0;i<keys.size();++i) {
            u32(static_cast<uint32_t>(keys[i]));
            u32(static_cast<uint32_t>(keys[i]>>32U));
            u32(4U*table[i].rank + (table[i].label=='W' ? 1U : table[i].label=='L' ? 2U : 0U));
        }
        file.close();
        insist(static_cast<bool>(file),"failed to write stitched certificate");
    }
    std::cout << "Board-only slice; both turns\n"
             <<"states="<<keys.size()<<" edges="<<edges<<" cross_slice="<<cross<<"\n"
             <<"win="<<totals[0]<<" loss="<<totals[1]<<" draw="<<totals[2]
             <<" max_rank="<<maxRank<<"\n";
    return 0;
}

int one_man_slice(const char* fourFile,const char* fiveFile,const char* out,int ownKings,int manSide=0) {
    insist(ownKings>=0 && ownKings<=3,"same-colour king count must be 0–3");
    const int redKings = manSide ? 4-ownKings : ownKings;
    test_rules();
    const Import four(fourFile,Format::four), kings(fiveFile,Format::kings);
    std::vector<Key> keys;
    std::unordered_map<Key,Id> ids;
    Board b{};
    // Exactly one man, of the specified colour; enumerate the board directly.
    const std::array<size_t,4> expected{1762040,7048160,10572240,7048160};
    keys.reserve(expected[ownKings]);
    ids.reserve(expected[ownKings]);
    std::function<void(int,int,int)> addKings=[&](int sq,int rk,int wk) {
        const int left=rk+wk;
        if(!left) {
            for(int side : {0,1}) {
                Key k=pack(b,side);
                insist(ids.emplace(k,keys.size()).second,"duplicate slice key");
                keys.push_back(k);
            }
            return;
        }
        for(int i=sq;i<=32-left;++i) if(!b[i]) {
            if(rk) { b[i]=RK; addKings(i+1,rk-1,wk); }
            if(wk) { b[i]=WK; addKings(i+1,rk,wk-1); }
            b[i]=E;
        }
    };
    for(int m=manSide ? 4 : 0; m<(manSide ? 32 : 28);++m) {
        b[m]=manSide ? W : R; addKings(0,redKings,4-redKings); b[m]=E;
    }
    insist(keys.size()==expected[ownKings],"incorrect material coverage");
    auto boundary=[&](Key k) {
        // Sentinel at 7*n makes the key >=2^36 for exactly five pieces.
        return k >= (Key{1}<<36U) ? kings.at(k) : four.at(k);
    };
    std::cout<<"Slice: "<<(manSide?"W":"R")<<" man=1, R kings="<<redKings
             <<", W kings="<<(4-redKings)<<"\n";
    const char* magic = manSide ? "CHK6" : ownKings ? "CHK5" : "CHK3";
    const unsigned mode = manSide || ownKings ? static_cast<unsigned>(ownKings) : 5;
    return solve_slice(keys,ids,boundary,out,magic,mode);
}

int two_man_slice(const char* f4,const char* fr,const char* fw,const char* out,int rk) {
    insist(0<=rk && rk<=3,"two-man signature must have 0–3 red kings");
    const int wk=3-rk;
    test_rules();
    const Import four(f4,Format::four), red(fr,Format::mixed), white(fw,Format::whiteMixed);
    const auto matchingMode=[](const Import& source,uint32_t magic,uint32_t mode) {
        const auto* b=source.source.bytes+(source.indexed?4:0);
        return get32(b)==magic && get32(b+4)==mode;
    };
    insist(matchingMode(red,rk?0x354b4843U:0x334b4843U,rk?rk:5),"wrong red promotion table");
    insist(matchingMode(white,0x364b4843U,wk),"wrong white promotion table");
    std::vector<Key> keys;
    std::unordered_map<Key,Id> ids;
    const size_t expected=2*(28*28-24)*(30*29*28/6)*(rk==1 || rk==2 ? 3 : 1);
    keys.reserve(expected);
    ids.reserve(expected);
    Board b{};
    for(int rm=0;rm<28;++rm) {
        b[rm]=R;
        for(int wm=4;wm<32;++wm) if(!b[wm]) {
            b[wm]=W;
            for(int a=0;a<30;++a) if(!b[a])
                for(int c=a+1;c<31;++c) if(!b[c])
                    for(int d=c+1;d<32;++d) if(!b[d]) {
                        // Numeric mask order fixes deterministic wire order.
                        for(unsigned mask=0;mask<8;++mask) {
                            if(std::popcount(mask)!=rk) continue;
                            b[a]=(mask&1U)?RK:WK;
                            b[c]=(mask&2U)?RK:WK;
                            b[d]=(mask&4U)?RK:WK;
                            for(int player : {0,1}) {
                                Key key=pack(b,player);
                                insist(ids.emplace(key,keys.size()).second,"duplicate two-man key");
                                keys.push_back(key);
                            }
                        }
                        b[a]=b[c]=b[d]=E;
                    }
            b[wm]=E;
        }
        b[rm]=E;
    }
    insist(keys.size()==expected,"incorrect two-man coverage");
    auto boundary=[&](Key k) {
        if(k < (Key{1}<<36U)) return four.at(k);
        for(Key cells=k>>1; cells>1; cells>>=7) {
            const unsigned code=cells&3U;
            if(code==0) return red.at(k);
            if(code==2) return white.at(k);
        }
        throw std::runtime_error("bad two-man boundary signature");
    };
    std::cout<<"Slice: one red man, "<<rk<<" red kings vs one white man, "<<wk<<" white kings\n";
    return solve_slice(keys,ids,boundary,out,"CHK7",rk);
}

int same_men_slice(const char* f4,const char* fp,const char* out,int men,int own,int colour) {
    insist(2<=men && men<=4 && 0<=own && own<=4-men && 0<=colour && colour<=1,"bad same-men material");
    const Import four(f4,Format::four), promotion(fp,
        men>2 ? Format::sameMen : colour ? Format::whiteMixed : Format::mixed);
    const auto* h=promotion.source.bytes+(promotion.indexed?4:0);
    const unsigned depMode=men>2 ? 8*(men-1)+4*colour+own+1 : own+1;
    insist(get32(h+4)==depMode,"wrong same-men promotion signature");
    auto choose=[](size_t n,size_t k) {
        size_t x=1;
        for(size_t i=0;i<k;++i) x=x*(n-i)/(i+1);
        return x;
    };
    const size_t expected=2*choose(28,men)*choose(32-men,5-men)*choose(5-men,own);
    std::vector<Key> keys;
    std::unordered_map<Key,Id> ids;
    keys.reserve(expected);
    ids.reserve(expected);
    Board b{};
    const int rk=colour ? 5-men-own : own;
    std::function<void(int,int,int)> addKings=[&](int pos,int r,int w) {
        if(!(r+w)) {
            for(int turn : {0,1}) {
                const Key key=pack(b,turn);
                insist(ids.emplace(key,keys.size()).second,"duplicate same-men key");
                keys.push_back(key);
            }
            return;
        }
        for(int sq=pos;sq<=32-r-w;++sq) if(!b[sq]) {
            if(r) { b[sq]=RK; addKings(sq+1,r-1,w); }
            if(w) { b[sq]=WK; addKings(sq+1,r,w-1); }
            b[sq]=E;
        }
    };
    const int last=colour?32:28;
    std::function<void(int,int)> addMen=[&](int pos,int left) {
        if(!left) { addKings(0,rk,5-men-rk); return; }
        for(int sq=pos;sq<=last-left;++sq) {
            b[sq]=colour?W:R;
            addMen(sq+1,left-1);
            b[sq]=E;
        }
    };
    addMen(colour?4:0,men);
    insist(keys.size()==expected,"incorrect same-men coverage");
    auto boundary=[&](Key k) {
        return k < (Key{1}<<36U) ? four.at(k) : promotion.at(k);
    };
    std::cout<<"Same-men slice: colour="<<colour<<", men="<<men<<", own kings="<<own<<"\n";
    return solve_slice(keys,ids,boundary,out,"CHK8",8*men+4*colour+own);
}

using Material=std::array<int,4>; // red man, red king, white man, white king
unsigned materialMode(Material m) {
    return (m[0]*512U)+(m[1]*64U)+(m[2]*8U)+m[3];
}
Material importMaterial(const Import& dep) {
    const auto* h=dep.source.bytes+(dep.indexed?4:0);
    const int n=get32(h+4);
    switch(get32(h)) {
    case 0x334b4843U: return {1,0,0,4};
    case 0x354b4843U: return {1,n,0,4-n};
    case 0x364b4843U: return {0,4-n,1,n};
    case 0x374b4843U: return {1,n,1,3-n};
    case 0x384b4843U: {
        const int men=n/8, own=n%4;
        return n%8<4 ? Material{men,own,0,5-men-own} : Material{0,5-men-own,men,own};
    }
    case 0x394b4843U: return {n/512,(n/64)%8,(n/8)%8,n%8};
    default: throw std::runtime_error("wrong material dependency magic");
    }
}
Material materialOf(Key k) {
    Material m{};
    for(k>>=1; k>1; k>>=7) ++m[k&3U];
    return m;
}

int multi_men_slice(const char* f4,const char* fr,const char* fw,const char* out,
                    Material m) {
    insist(std::all_of(m.begin(),m.end(),[](int n){ return 0<=n && n<=5; }) &&
           m[0]>0 && m[2]>0 && m[0]+m[2]>=3 && m[0]+m[1]+m[2]+m[3]==5,
           "invalid mixed multi-men material");
    auto mr=m,mw=m;
    --mr[0]; ++mr[1]; --mw[2]; ++mw[3];
    const Import four(f4,Format::four), red(fr,Format::promotion), white(fw,Format::promotion);
    insist(importMaterial(red)==mr && importMaterial(white)==mw,"wrong multi-men promotion signatures");
    auto choose=[](int n,int k) {
        size_t x=1;
        if(k>n || k<0) return size_t{0};
        for(int i=0;i<k;++i) x=x*(n-i)/(i+1);
        return x;
    };
    size_t pairs=0;
    for(int overlap=0;overlap<=m[0];++overlap)
        pairs+=choose(24,overlap)*choose(4,m[0]-overlap)*choose(28-overlap,m[2]);
    const size_t expected=2*pairs*choose(32-m[0]-m[2],m[1]+m[3])*choose(m[1]+m[3],m[1]);
    std::vector<Key> keys;
    std::unordered_map<Key,Id> ids;
    keys.reserve(expected);
    ids.reserve(expected);
    Board b{};
    std::function<void(int,int,int)> kings=[&](int pos,int r,int w) {
        if(!(r+w)) {
            for(int turn : {0,1}) {
                const Key key=pack(b,turn);
                insist(ids.emplace(key,keys.size()).second,"duplicate multi-men key");
                keys.push_back(key);
            }
            return;
        }
        for(int q=pos;q<=32-r-w;++q) if(!b[q]) {
            if(r) { b[q]=RK; kings(q+1,r-1,w); }
            if(w) { b[q]=WK; kings(q+1,r,w-1); }
            b[q]=E;
        }
    };
    std::function<void(int,int)> menW=[&](int pos,int left) {
        if(!left) { kings(0,m[1],m[3]); return; }
        for(int q=pos;q<=32-left;++q) if(!b[q]) {
            b[q]=W; menW(q+1,left-1); b[q]=E;
        }
    };
    std::function<void(int,int)> menR=[&](int pos,int left) {
        if(!left) { menW(4,m[2]); return; }
        for(int q=pos;q<=28-left;++q) {
            b[q]=R; menR(q+1,left-1); b[q]=E;
        }
    };
    menR(0,m[0]);
    insist(keys.size()==expected,"incorrect multi-men coverage");
    auto boundary=[&](Key k) {
        if(k < (Key{1}<<36U)) return four.at(k);
        const auto child=materialOf(k);
        if(child==mr) return red.at(k);
        insist(child==mw,"unexpected multi-men boundary signature");
        return white.at(k);
    };
    return solve_slice(keys,ids,boundary,out,"CHK9",materialMode(m));
}

int six_kings_slice(const char* f5,const char* out,int rk) {
    insist(rk==1 || rk==5,"six-king pilot expects 1 or 5 red kings");
    const Import five(f5,Format::kings);
    constexpr size_t expected=10874304;
    std::vector<Key> keys;
    std::unordered_map<Key,Id> ids;
    keys.reserve(expected);
    ids.reserve(expected);
    Board b{};
    std::function<void(int,int,int)> generate=[&](int pos,int red,int white) {
        if(!(red+white)) {
            for(int player : {0,1}) {
                Key key=pack(b,player);
                insist(ids.emplace(key,keys.size()).second,"duplicate six-king key");
                keys.push_back(key);
            }
            return;
        }
        for(int i=pos;i<=32-red-white;++i) {
            if(red) { b[i]=RK; generate(i+1,red-1,white); }
            if(white) { b[i]=WK; generate(i+1,red,white-1); }
            b[i]=E;
        }
    };
    generate(0,rk,6-rk);
    insist(keys.size()==expected,"wrong six-king coverage count");
    auto boundary=[&](Key k) {
        insist(k < (Key{1}<<43U),"six-king boundary must capture");
        return five.at(k);
    };
    return solve_slice(keys,ids,boundary,out,"CK10",rk);
}

// Only explore decreasing-rank nodes needed to choose a policy at one root.
template<class Label>
int ranked_clock_witness(const Import& roots, Label label, const char* out, unsigned rankCap=UINT32_MAX) {
    Key root=0;
    unsigned best=0;
    for(size_t i=0;i<roots.n;++i) {
        const auto r=roots.row(i);
        if((r.data&3U)==1U && (r.data>>2)<=rankCap && (!root || (r.data>>2)>best)) { root=r.key; best=r.data>>2; }
    }
    insist(root!=0,"no winning row in mixed certificate");
    const auto pattern = [](Key key) {
        unsigned count=0;
        uint32_t men=0;
        for(key>>=1; key>1; key>>=7) {
            ++count;
            if(!(key&1U)) men |= uint32_t{1} << ((key>>2)&31U);
        }
        return std::pair{count,men};
    };
    using Bounds=std::pair<unsigned,unsigned>; // peak streak, prefix streak
    struct Policy { Bounds quiet{}; Key choice=0; };
    std::unordered_map<Key,Policy> memo;
    std::function<Policy(Key, Result)> solve=[&](Key k, Result r) -> Policy {
        if(auto it=memo.find(k); it!=memo.end()) return it->second;
        insist(r.label=='W' || r.label=='L',"nondecisive node in witness search");
        auto m=moves(k);
        Policy p;
        if(m.terminal!='?') {
            insist(r.label==m.terminal && !r.rank,"invalid witness terminal");
        } else {
            const bool win=r.label=='W';
            if(win) p.quiet={UINT32_MAX,UINT32_MAX};
            for(Key t:m.next) {
                const auto child=label(t);
                const bool eligible=child.label==(win?'L':'W') && child.rank<r.rank;
                if(!eligible) {
                    insist(win,"loss node has nondecreasing or nonwinning response");
                    continue;
                }
                auto [peak,lead]=solve(t,child).quiet;
                lead=pattern(k)==pattern(t) ? lead+1 : 0;
                const Bounds branch{std::max(peak,lead),lead};
                if(win) {
                    if(branch<p.quiet) p={branch,t};
                } else {
                    p.quiet={std::max(p.quiet.first,branch.first),std::max(p.quiet.second,branch.second)};
                }
            }
            if(win) insist(p.choice!=0,"no descending win witness");
        }
        memo.emplace(k,p);
        return p;
    };
    const auto plan=solve(root,label(root));
    insist(plan.quiet.first<80,"ranked policy does not fit the draw clock");
    std::ofstream f(out);
    insist(f.is_open(),"could not open mixed witness output");
    f<<"key,tag,rank,lead,choice\n";
    std::vector<Key> support{root};
    std::unordered_map<Key,bool> seen{{root,true}};
    auto visit=[&](Key k) { if(seen.emplace(k,true).second) support.push_back(k); };
    for(size_t i=0;i<support.size();++i) {
        const Key k=support[i];
        const auto r=label(k);
        const auto p=memo.at(k);
        f<<k<<','<<r.label<<','<<r.rank<<','<<p.quiet.second<<','<<p.choice<<'\n';
        if(r.label=='L') { for(Key t:moves(k).next) visit(t); }
        else if(p.choice) visit(p.choice);
    }
    f.close();
    insist(static_cast<bool>(f),"failed to write mixed witness output");
    std::cout<<"root_key="<<root<<" decisive_rank="<<best<<" max_policy_quiet="<<plan.quiet.first
             <<" support_states="<<support.size()<<" searched_states="<<memo.size()<<'\n';
    return 0;
}

int mixed_clock_witness(const char* f4, const char* f5, const char* fm, const char* out) {
    const Import four(f4,Format::four), kings(f5,Format::kings), mixed(fm,Format::mixed);
    const auto label = [&](Key k) -> Result {
        if(k < (Key{1} << 36)) return four.at(k);
        // The key encodes the piece kind in its least-significant cell bit.
        for(Key x=k>>1; x>1; x>>=7) if(!(x&1U)) return mixed.at(k);
        return kings.at(k);
    };
    return ranked_clock_witness(mixed,label,out);
}

int two_man_clock_witness(const char* f4,const char* f5,const char* fr,const char* fw,const char* fs,const char* out,unsigned rankCap) {
    const Import four(f4,Format::four), red(fr,Format::mixed), white(fw,Format::whiteMixed),
                 seed(fs,Format::twoMan), kings(f5,Format::kings);
    const auto label=[&](Key k) {
        if(k < (Key{1}<<36U)) return four.at(k);
        unsigned mask=0;
        for(Key x=k>>1; x>1; x>>=7) {
            if((x&3U)==0) mask|=1;
            if((x&3U)==2) mask|=2;
        }
        if(mask==1) return red.at(k);
        if(mask==2) return white.at(k);
        if(mask==0) return kings.at(k);
        return seed.at(k);
    };
    return ranked_clock_witness(seed,label,out,rankCap);
}

int same_men_clock_witness(const char* f4,const char* f5,const char* fp,const char* fs,const char* out) {
    const Import four(f4,Format::four), kings(f5,Format::kings), seed(fs,Format::sameMen);
    const auto* h=seed.source.bytes+(seed.indexed?4:0);
    const unsigned mode=get32(h+4);
    insist(mode/8==2 && mode%4<=2,"clock witness expects exactly two same-colour men");
    const Import promotion(fp,mode%8>=4?Format::whiteMixed:Format::mixed);
    const auto* p=promotion.source.bytes+(promotion.indexed?4:0);
    insist(get32(p+4)==mode%4+1,"wrong one-man witness dependency");
    const auto label=[&](Key k) {
        if(k < (Key{1}<<36U)) return four.at(k);
        unsigned count=0;
        for(Key x=k>>1; x>1; x>>=7) if(!(x&1U)) ++count;
        if(!count) return kings.at(k);
        if(count==1) return promotion.at(k);
        insist(count==2,"unexpected same-men witness dependency");
        return seed.at(k);
    };
    return ranked_clock_witness(seed,label,out);
}

int multi_men_clock_witness(int argc,char** argv) {
    // argv: mode, CHK1, CHK2, root CHK9, out, promotion closure files...
    const Import four(argv[2],Format::four), kings(argv[3],Format::kings), root(argv[4],Format::multiMen);
    std::unordered_map<unsigned,std::unique_ptr<Import>> deps;
    for(int i=6;i<argc;++i) {
        auto p=std::make_unique<Import>(argv[i],Format::witness);
        const auto mode=materialMode(importMaterial(*p));
        insist(deps.emplace(mode,std::move(p)).second,"duplicate material in witness dependencies");
    }
    const auto rootMode=materialMode(importMaterial(root));
    const auto label=[&](Key key) {
        if(key < (Key{1}<<36U)) return four.at(key);
        const auto m=materialOf(key);
        if(!(m[0]+m[2])) return kings.at(key);
        const auto mode=materialMode(m);
        if(mode==rootMode) return root.at(key);
        const auto it=deps.find(mode);
        insist(it!=deps.end(),"missing transitive promotion dependency");
        return it->second->at(key);
    };
    return ranked_clock_witness(root,label,argv[5]);
}

int six_king_clock_witness(const char* f5,const char* fs,const char* out,unsigned rankCap) {
    const Import five(f5,Format::kings), six(fs,Format::sixKings);
    return ranked_clock_witness(six,[&](Key key) {
        return key < (Key{1}<<43U) ? five.at(key) : six.at(key);
    },out,rankCap);
}

}
int main(int argc,char** argv) try {
    if(argc==6 && std::string(argv[1])=="--mixed-clock-witness")
        return mixed_clock_witness(argv[2],argv[3],argv[4],argv[5]);
    if((argc>=4 && argc<=6) && std::string(argv[1])=="--one-man-slice")
        return one_man_slice(argv[2],argv[3],argc>=5 ? argv[4] : nullptr,argc==6 ? std::stoi(argv[5]) : 0);
    if(argc==6 && std::string(argv[1])=="--white-man-slice")
        return one_man_slice(argv[2],argv[3],argv[4],std::stoi(argv[5]),1);
    if(argc==6 && std::string(argv[1])=="--two-man-seed")
        return two_man_slice(argv[2],argv[3],argv[4],argv[5],0);
    if(argc==7 && std::string(argv[1])=="--two-man-slice")
        return two_man_slice(argv[2],argv[3],argv[4],argv[5],std::stoi(argv[6]));
    if((argc==8 || argc==9) && std::string(argv[1])=="--two-man-clock-witness")
        return two_man_clock_witness(argv[2],argv[3],argv[4],argv[5],argv[6],argv[7],argc==9 ? std::stoul(argv[8]) : UINT32_MAX);
    if(argc==8 && std::string(argv[1])=="--same-men-slice")
        return same_men_slice(argv[2],argv[3],argv[4],std::stoi(argv[5]),std::stoi(argv[6]),std::stoi(argv[7]));
    if(argc==7 && std::string(argv[1])=="--same-men-clock-witness")
        return same_men_clock_witness(argv[2],argv[3],argv[4],argv[5],argv[6]);
    if(argc==10 && std::string(argv[1])=="--multi-men-slice")
        return multi_men_slice(argv[2],argv[3],argv[4],argv[5],{std::stoi(argv[6]),std::stoi(argv[7]),std::stoi(argv[8]),std::stoi(argv[9])});
    if(argc>=7 && std::string(argv[1])=="--multi-men-clock-witness")
        return multi_men_clock_witness(argc,argv);
    if(argc==5 && std::string(argv[1])=="--six-king-slice")
        return six_kings_slice(argv[2],argv[3],std::stoi(argv[4]));
    if((argc==5 || argc==6) && std::string(argv[1])=="--six-king-clock-witness")
        return six_king_clock_witness(argv[2],argv[3],argv[4],argc==6 ? std::stoul(argv[5]) : UINT32_MAX);
    bool dump=argc==2 && std::string(argv[1])=="--two-kings";
    bool clockWitness=argc==4 && std::string(argv[2])=="--clock-witness";
    bool clockSummary=clockWitness || ((argc==3 || argc==4) && std::string(argv[2])=="--clock-summary");
    bool kingsOnly=(argc==2 || argc==3) && std::string(argv[1])=="--five-kings";
    bool certificate=(argc==4 && std::string(argv[2])=="--certificate") || (kingsOnly && argc==3);
    if(argc!=1 && argc!=2 && argc!=4 && !(kingsOnly && argc==3) && !clockSummary)
        throw std::runtime_error("usage: tablebase [max-pieces [r|w BOARD | --certificate FILE]] or tablebase --five-kings [FILE]");
    int limit=dump ? 2 : kingsOnly ? 5 : argc>1 ? std::stoi(argv[1]) : 3;
    std::string alphabet=".rRwW";
    Board query{};
    int querySide=0;
    if(argc==4 && !certificate && !clockSummary) {
        std::string turn=argv[2], cells=argv[3];
        insist(turn=="r" || turn=="w","side to move must be r or w");
        querySide=turn=="w";
        insist(cells.size()==32,"query board must contain 32 playable squares");
        int count=0;
        for(unsigned i=0;i<32;++i) {
            auto piece=alphabet.find(cells[i]);
            insist(piece!=std::string::npos,"use only .rRwW in the query board");
            insist(!crowns(piece,i),"query includes an uncrowned man on its promotion row");
            query[i]=piece;
            count+=piece!=E;
        }
        insist(count>=1 && count<=limit,"query outside the piece limit");
    }
    if(limit<1 || (!kingsOnly && limit>4)) throw std::runtime_error("piece limit must be between 1 and 4");
    test_rules();
    std::vector<Key> keys;
    std::unordered_map<Key,Id> ids;
    Board board{};
    if(limit>=4) {
        keys.reserve(16000000);
        ids.reserve(16000000);
    }
    std::function<void(int,int)> enumerate=[&](int start,int depth) {
        if(depth) for(int s : {0,1}) {
            Key k=pack(board,s);
            insist(ids.emplace(k,keys.size()).second,"duplicate position key");
            keys.push_back(k);
            insist(unpack(k)==board,"position key does not round-trip");
        }
        if(depth==limit) return;
        for(int sq=start;sq<32;++sq) for(int p : {R,RK,W,WK}) {
            if(crowns(p,sq) || (kingsOnly && !king(p))) continue; // an unpromoted man cannot be on its promotion row
            board[sq]=p;
            enumerate(sq+1,depth+1);
            board[sq]=E;
        }
    };
    enumerate(0,0);
    std::vector<std::vector<Id>> predecessors(keys.size());
    std::vector<unsigned> remaining(keys.size()),rank(keys.size());
    std::vector<char> label(keys.size(),'?');
    std::vector<Id> queue;
    for(Id i=0;i<keys.size();++i) {
        auto m=moves(keys[i]);
        remaining[i]=static_cast<unsigned>(m.next.size());
        for(auto k:m.next) predecessors.at(ids.at(k)).push_back(i);
        if(m.terminal!='?') { label[i]=m.terminal; queue.push_back(i); }
    }
    for(size_t i=0;i<queue.size();++i) {
        Id now=queue[i];
        for(Id pred : predecessors[now]) if(label[pred]=='?') {
            if(label[now]=='L') label[pred]='W';
            else if(--remaining[pred]==0) label[pred]='L';
            if(label[pred]!='?') { rank[pred]=rank[now]+1; queue.push_back(pred); }
        }
    }
    // Revisit every successor to check local witnesses independently of the
    // propagation counters. This is a runtime check, not Lean certification.
    std::array<std::array<uint64_t,3>,6> hist{};
    uint64_t edges=0;
    unsigned maxRank=0;
    for(Id i=0;i<keys.size();++i) {
        auto m=moves(keys[i]);
        auto b=unpack(keys[i]);
        auto count=std::count_if(b.begin(),b.end(),[](int p){return p!=E;});
        char v=label[i];
        maxRank=std::max(maxRank,rank[i]);
        hist[count][v=='W' ? 0 : v=='L' ? 1 : 2]++;
        Board reflected{};
        for(unsigned sq=0; sq<32; ++sq) if(b[sq])
            reflected[31-sq] = b[sq] + (side(b[sq]) ? -2 : 2);
        insist(label[ids.at(pack(reflected,1-(keys[i]&1U)))]==v,"turn/colour rotation changed the value");
        edges+=m.next.size();
        if(m.terminal!='?') { insist(v==m.terminal && rank[i]==0,"wrong terminal"); continue; }
        bool hasL=false, hasD=false, hasLowerL=false, allLowerW=true;
        for(Key k : m.next) {
            Id j=ids.at(k);
            hasL |= label[j]=='L';
            hasD |= label[j]=='?';
            hasLowerL |= label[j]=='L' && rank[j]<rank[i];
            allLowerW &= label[j]=='W' && rank[j]<rank[i];
        }
        insist(v=='W' ? hasLowerL : v=='L' ? allLowerW : !hasL && hasD,
               "position fails rank or draw certificate");
    }
    if(clockSummary) {
        // Sufficient upper bound for the particular ranked board-only policy.
        // It is not part of the Lean-replayed certificate yet.
        std::vector<std::pair<unsigned,unsigned>> quiet(keys.size());
        auto pattern=[](Key key) {
            unsigned n=0;
            uint32_t men=0;
            for(key >>= 1U; key>1; key >>= 7U) {
                ++n;
                if(!(key&1U)) men|=uint32_t{1}<<((key>>2U)&31U);
            }
            return std::pair{n,men};
        };
        auto later=[&](Id i,Id j) {
            auto [peak,lead]=quiet[j];
            lead=pattern(keys[i])==pattern(keys[j]) ? lead+1 : 0;
            return std::pair{std::max(peak,lead),lead};
        };
        std::array<uint64_t,6> safe{},unsettled{};
        std::array<unsigned,6> peaks{};
        uint64_t total=0;
        for(Id i : queue) {
            auto m=moves(keys[i]);
            if(m.terminal=='?') {
                if(label[i]=='W') {
                    quiet[i]={UINT32_MAX,UINT32_MAX};
                    for(Key k : m.next) {
                        Id j=ids.at(k);
                        if(label[j]=='L' && rank[j]<rank[i])
                            quiet[i]=std::min(quiet[i],later(i,j));
                    }
                    insist(quiet[i].first!=UINT32_MAX,"missing ranked clock witness");
                } else {
                    for(Key k : m.next) {
                        Id j=ids.at(k);
                        insist(label[j]=='W' && rank[j]<rank[i],"invalid clock-replay edge");
                        auto d=later(i,j);
                        quiet[i].first=std::max(quiet[i].first,d.first);
                        quiet[i].second=std::max(quiet[i].second,d.second);
                    }
                }
            }
            unsigned n=pattern(keys[i]).first;
            peaks[n]=std::max(peaks[n],quiet[i].first);
            (quiet[i].first<80 ? safe[n] : unsettled[n])++;
            ++total;
        }
        if(clockWitness) {
            Id root=0;
            for(Id i:queue) if(label[i]=='W' && (label[root]!='W' || rank[i]>rank[root])) root=i;
            insist(label[root]=='W',"no winning clock witness");
            std::vector<bool> seen(keys.size(),false);
            std::vector<Id> support{root};
            std::vector<Key> choices{0};
            seen[root]=true;
            for(size_t at=0;at<support.size();++at) {
                Id i=support[at];
                auto m=moves(keys[i]);
                if(m.terminal!='?') continue;
                auto visit=[&](Id j) {
                    if(!seen[j]) {seen[j]=true;support.push_back(j);choices.push_back(0);}
                };
                if(label[i]=='L') {
                    for(Key k:m.next) visit(ids.at(k));
                } else {
                    for(Key k:m.next) {
                        Id j=ids.at(k);
                        if(label[j]=='L' && rank[j]<rank[i] && later(i,j)==quiet[i]) {
                            choices[at]=k;visit(j);break;
                        }
                    }
                    insist(choices[at]!=0,"missing chosen policy action");
                }
            }
            std::ofstream f(argv[3]);
            insist(f.is_open(),"could not open witness support");
            f<<"key,tag,rank,lead,choice\n";
            for(size_t i=0;i<support.size();++i) {
                Id j=support[i];
                f<<keys[j]<<','<<label[j]<<','<<rank[j]<<','<<quiet[j].second<<','<<choices[i]<<'\n';
            }
            f.close();insist(static_cast<bool>(f),"failed to write witness support");
            std::cout<<"root_key="<<keys[root]<<" decisive_rank="<<rank[root]
                     <<" max_policy_quiet="<<quiet[root].first<<" support_states="<<support.size()<<'\n';
            return 0;
        }
        if(argc==4) {
            std::ofstream file(argv[3],std::ios::binary|std::ios::trunc);
            insist(file.is_open(),"could not open clock certificate");
            auto u32=[&](uint32_t x) {
                for(unsigned j=0;j<4;++j) file.put(static_cast<char>((x>>(8*j))&255U));
            };
            file.write("CHK4",4);u32(limit);
            for(Id i=0;i<keys.size();++i) {
                u32(static_cast<uint32_t>(keys[i]));
                u32(4U*rank[i]+(label[i]=='W' ? 1U : label[i]=='L' ? 2U : 0U));
                u32(quiet[i].second);
            }
            file.close();
            insist(static_cast<bool>(file),"failed to write clock certificate");
        }
        std::cout<<"pieces,decisive_safe_under_80,not_established,max_chosen_policy_quiet_streak\n";
        for(int n=1;n<=limit;++n)
            std::cout<<n<<','<<safe[n]<<','<<unsettled[n]<<','<<peaks[n]<<'\n';
        std::cout<<"decisive="<<total<<" (runtime check, no Lean clock-policy replay)\n";
        return 0;
    }
    if(certificate) {
        std::ofstream f(argv[kingsOnly ? 2 : 3],std::ios::binary|std::ios::trunc);
        insist(f.is_open(),"could not open certificate file");
        auto u32=[&](uint32_t x) {
            for(unsigned i=0;i<4;++i) f.put(static_cast<char>((x>>(8*i))&255U));
        };
        f.write(kingsOnly ? "CHK2" : "CHK1",4);
        u32(limit);
        for(Id i=0;i<keys.size();++i) {
            u32(static_cast<uint32_t>(keys[i]));
            if(kingsOnly) u32(static_cast<uint32_t>(keys[i]>>32U));
            u32(4U*rank[i]+(label[i]=='W' ? 1U : label[i]=='L' ? 2U : 0U));
        }
        f.close();
        insist(static_cast<bool>(f),"failed to write certificate file");
    }
    if(dump) {
        for(int a=0;a<32;++a) for(int b=0;b<32;++b) if(a!=b) {
            Board two{};
            two[a]=RK; two[b]=WK;
            char r=label[ids.at(pack(two,0))];
            std::cout<<a<<','<<b<<','<<(r=='?' ? 'D' : r)<<'\n';
        }
        return 0;
    }
    if(kingsOnly) std::cout<<"all-kings material only\n";
    std::cout<<"pieces,win,loss,draw\n";
    for(int n=1;n<=limit;++n)
        std::cout<<n<<','<<hist[n][0]<<','<<hist[n][1]<<','<<hist[n][2]<<'\n';
    std::cout<<"states="<<keys.size()<<" edges="<<edges<<" all local certificates checked\n";
    std::cout<<"max_decisive_rank="<<maxRank<<'\n';
    if(argc==4 && !certificate && !clockSummary) {
        Key key=pack(query,querySide);
        Id i=ids.at(key);
        auto m=moves(key);
        std::cout<<"result="<<(label[i]=='?' ? 'D' : label[i])<<" rank="<<rank[i]<<'\n';
        std::cout<<"optimal successor boards (opponent to move):\n";
        for(Key child : m.next) {
            Id j=ids.at(child);
            if(label[i]=='W' && (label[j]!='L' || rank[j]>=rank[i])) continue;
            if(label[i]=='?' && label[j]!='?') continue;
            if(label[i]=='L' && rank[j]+1U!=rank[i]) continue;
            for(int p : unpack(child)) std::cout<<alphabet[p];
            std::cout<<'\n';
        }
    }
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n'; return 1;
}
