// Independent replay of the exact non-contact stages. The graph uses
// coordinates and a lookup map. Checker-play traces are filtered for
// maximal use, then by the higher die. No producer headers are imported.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <openssl/evp.h>
#include <stdexcept>
#include <sys/mman.h>
#include <unordered_map>
#include <unistd.h>
#include <vector>
using namespace std;
namespace {
using U=uint64_t;
using Key=uint32_t;
void check(bool b,const char* e){if(!b)throw runtime_error(e);}
inline void verify(bool b,const char* e){if(!b)[[unlikely]]{cerr<<e<<endl;abort();}}
using List=array<unsigned char,6>;
struct Steps{Key child[6];int len=0;};
Key code(List a){
    Key k=0;for(auto i:a)k=32*k+i;
    return k;
}
struct Play{
    vector<Key> ends,spare;
    pair<int,int> priority;
    void walk(Key id,int d,int e,const vector<array<Steps,6>>& one,
              vector<Key>& used,Key& clock){
        ends.clear();ends.push_back(id);
        int len=0;
        while(len<(d==e?4:2)){
            spare.clear();++clock;
            for(Key j:ends){
                auto& v=one[j][len?e:d];
                // An early terminal trace contributes no extension.
                // Keep it only if no trace can play another die.
                for(int k=0;k<v.len;k++)if(used[v.child[k]]!=clock){
                    used[v.child[k]]=clock;
                    spare.push_back(v.child[k]);
                }
            }
            if(spare.empty())break;
            ends.swap(spare);++len;
        }
        priority={len,len==1?d+1:0};
    }
};
struct Edges{
    Key offset[22]{};
    int far=0,tall=0;
};
struct Model{
    int count,lim[24]{};
    int n=0,m=0;
    vector<Edges> options;
    array<vector<Key>,24> data;
    vector<int> first;
    vector<vector<pair<int,int>>> shorten;
    array<int,21> freq{};
    U choices=0;
    void enumerate(int slot,int prev,List a,vector<List>& boards){
        if(slot==6){boards.push_back(a);return;}
        for(int x=0;x<=prev;x++){
            a[slot]=x;enumerate(slot+1,x,a,boards);
        }
    }
    explicit Model(int top):count(top){
        vector<List> sides;
        enumerate(6-count,23,{},sides);
        n=int(sides.size())-1;
        unordered_map<Key,Key> ids;
        ids.reserve(n+1);
        options.resize(n+1);
        for(int i=0;i<=n;i++){
            int p=sides[i][6-count];
            options[i].far=p;lim[p]=i;
            check(ids.emplace(code(sides[i]),i).second,"duplicate side");
        }
        m=lim[12];
        vector<array<Steps,6>> one(n+1);
        for(int i=1;i<=n;i++){
            int p=options[i].far;
            for(int d=1;d<=6;d++){
                auto& v=one[i][d-1];
                for(int t=6-count;t<6;t++){
                    int x=sides[i][t];
                    if(!x)break;
                    if(t>6-count&&sides[i][t-1]==x)continue;
                    if(x<=d&&(p>6||(x<d&&x!=p)))continue;
                    auto a=sides[i];
                    a[t]=max(0,x-d);
                    for(int l=t;l+1<6&&a[l]<a[l+1];l++)swap(a[l],a[l+1]);
                    Key k=ids.at(code(a));
                    check(k<Key(i),"increasing die");
                    v.child[v.len++]=k;
                }
                check(v.len>0,"no legal step");
            }
        }
        unordered_map<Key,Key>().swap(ids);
        vector<List>().swap(sides);
        // Collect the final parent within each farthest-point class.
        // After that occurrence the next nonempty class determines
        // the maximum distance of any remaining useful opponent.
        vector<array<int,13>> last(m+1);
        Play a,b;
        vector<Key> used(n+1);
        Key clock=0;
        int hist[6][6]={};
        int mask=0;
        for(int d=0;d<6;d++)for(int e=d;e<6;e++)hist[d][e]=mask++;
        for(int x=0;x<6;x++)for(int y=0;y<6;y++)freq[hist[min(x,y)][max(x,y)]]++;
        for(int i=1;i<=n;i++){
            auto& o=options[i];
            auto& pool=data[o.far];
            o.offset[0]=pool.size();
            for(int d=0;d<6;++d)for(int e=d;e<6;++e){
                int r=hist[d][e];
                a.walk(i,d,e,one,used,clock);
                if(d!=e){
                    b.walk(i,e,d,one,used,clock);
                    if(b.priority>a.priority)a.ends.swap(b.ends);
                    else if(b.priority==a.priority)
                        a.ends.insert(a.ends.end(),b.ends.begin(),b.ends.end());
                }
                check(!a.ends.empty(),"no endpoints");
                clock++;
                for(Key j:a.ends)if(used[j]!=clock){
                    used[j]=clock;
                    check(int(j)<i,"cycle");
                    o.tall=max(o.tall,options[j].tall+1);
                    if(i<=m&&j)last[j][o.far]=i;
                    pool.push_back(j);choices++;
                }
                check(pool.size()<=numeric_limits<Key>::max(),"too many edges");
                o.offset[r+1]=pool.size();
            }
        }
        shorten.resize(m+1);first.resize(m+1);
        for(int k=1;k<=m;k++){
            check(options[k].tall<=27,"scale too short");
            int upper=lim[11];
            for(int p=12;p>=1;p--)if(int final=last[k][p]){
                shorten[final].push_back({k,upper});
                upper=lim[24-p];
            }
            first[k]=upper;
        }
        cerr<<"verified graph sides="<<n+1<<" stages="<<m<<" edges="<<choices<<endl;
    }
    int width(int id)const{return (options[id].tall+2)/3;}
    int against(int i)const{return lim[24-options[i].far];}
};

// Store (1−equity)/2, maximizing the opponent's loss on each roll.
// A leading digit equal to B, followed by zeros, represents one.
constexpr U R=46656,B=R*R;
constexpr int digits=9;
using Quad=array<uint32_t,4>;
using Record=array<Quad,digits>;
using Wire=array<array<uint16_t,4>,digits*2>;
using Hash=array<unsigned char,32>;
static_assert(sizeof(Record)==144&&sizeof(Wire)==144&&endian::native==endian::little);
struct Span{
    const Quad* start;int width;
    uint32_t at(int r,int f)const{return r<width?start[r][f]:0;}
    bool better(const Span& y,int f)const{
        if(start[0][f]!=y.start[0][f])return start[0][f]>y.start[0][f];
        for(int k=1;k<max(width,y.width);k++){
            auto a=at(k,f),b=y.at(k,f);
            if(a!=b)return a>b;
        }
        return false;
    }
};
struct Bank{
    Quad *base=nullptr;
    int start=0,finish=0,width=0;
    size_t bytes=0;
    void init(int l,int r,int w){
        start=l;finish=r;width=w;
        if(l>r)return;
        size_t payload=size_t(r-l+1)*w*sizeof(Quad);
        bytes=(payload+4095)/4096*4096;
        base=(Quad*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        check(base!=MAP_FAILED,"mapping");
        madvise(base,bytes,MADV_NOHUGEPAGE);
    }
    Quad *slot(int j)const{
        verify(base&&j>=start&&j<=finish,"missing live cell");
        return base+size_t(j-start)*width;
    }
    void trim(int begin,int end){
        if(!base)return;
        check(end<=finish,"tail");
        finish=end;
        if(begin>end){
            check(!munmap(base,bytes),"discard column");base=nullptr;return;
        }
        // Retire whole 256-record multiples at the left. Each such
        // multiple is a whole number of 4096-byte pages.
        int delta=(begin-start)/256*256;
        if(delta){
            size_t prefix=size_t(delta)*width*sizeof(Quad);
            check(!munmap(base,prefix),"discard prefix");
            base=(Quad*)((uintptr_t)base+prefix);bytes-=prefix;
            start+=delta;
        }
        size_t size=(size_t(end-start+1)*width*sizeof(Quad)+4095)/4096*4096;
        if(size<bytes)check(!munmap((char*)base+size,bytes-size),"discard tail");
        bytes=size;
    }
    ~Bank(){if(base&&base!=MAP_FAILED)munmap(base,bytes);}
};
using Sum=array<array<U,4>,digits>;
struct Count{
    U owned=0,center=0,pass=0,tie=0;
    void add(const Count& c){
        owned+=c.owned;center+=c.center;pass+=c.pass;tie+=c.tie;
    }
};
inline void flip(const Record& in,Record& out,int w){
    for(int f=0;f<4;f++){
        U debt=0;
        for(int i=w-1;i>0;i--){
            U x=in[i][f]+debt;
            out[i][f]=x?uint32_t(B-x):0;
            debt=x!=0;
        }
        verify(in[0][f]+debt<=B,"complement");
        out[0][f]=uint32_t(B-in[0][f]-debt);
    }
}
inline void toPublic(const Record& loss,Wire& wire,int w){
    Record price;
    flip(loss,price,w);
    wire={};
    for(int i=0;i<w;i++)for(int f=0;f<4;f++){
        wire[2*i][f]=price[i][f]/R;
        wire[2*i+1][f]=price[i][f]%R;
    }
}
inline void evaluate(Sum& total,int w,Record& out,Count& stats){
    Record price;
    for(int f=0;f<4;f++){
        // A and B exchange. Off and centered stay fixed.
        int dest=(f&1)?4-f:f;
        for(int i=w-1;i>0;i--){
            total[i-1][f]+=total[i][f]/B;total[i][f]%=B;
        }
        U carry=0;
        for(int i=0;i<w;i++){
            U t=total[i][f]+B*carry;
            verify(t/36<=B,"out of range");
            price[i][dest]=t/36;carry=t%36;
        }
        verify(!carry,"lost carry");
    }
    flip(price,out,w);
    U next=0;
    array<uint32_t,digits> doubleLoss;
    for(int k=w-1;k>0;k--){
        U z=U(out[k][1])*2+next;
        doubleLoss[k]=z%B;next=z/B;
    }
    U z=U(out[0][1])*2+next;
    if(z<B/2){doubleLoss.fill(0);stats.pass++;}
    else{
        doubleLoss[0]=z-B/2;
        bool indiff=true;
        for(int k=0;k<w;k++)if(doubleLoss[k]){indiff=false;break;}
        stats.tie+=indiff;
    }
    for(int f=2;f<4;f++){
        int k=0;
        while(k<w&&doubleLoss[k]==out[k][f])k++;
        if(k<w&&out[k][f]>doubleLoss[k]){
            for(;k<w;k++)out[k][f]=doubleLoss[k];
            if(f==2)stats.center++;else stats.owned++;
        }
    }
}
constexpr Quad zero{};
struct Audit{
    Model g;
    vector<Bank> table;
    vector<Wire> x,y;
    vector<Record> front;
    vector<Count> decisions;
    Count stats;
    ifstream proof;
    int maxPoint=23;
    explicit Audit(int n,string file):g(n),table(g.m+1),x(g.n+1),y(g.n+1),
        front(g.n+1),decisions(g.n+1),proof(file,ios::binary){
        check(bool(proof)&&sysconf(_SC_PAGESIZE)==4096,"input or platform");
    }
    template<class Load>
    void roll(int id,int w,Load load,Record& out,Count& c){
        Sum sum{};
        auto& opt=g.options[id];
        auto& pool=g.data[opt.far];
        for(int r=20;r>=0;r--){
            Key stop=opt.offset[r+1];
            Key j=opt.offset[r];
            auto v=load(pool[j]);
            Span best[4]={v,v,v,v};
            for(++j;j<stop;j++){
                v=load(pool[j]);
                for(int f=0;f<4;f++)if(v.better(best[f],f))best[f]=v;
            }
            for(int f=0;f<4;f++){
                verify(best[f].width<=w,"height");
                for(int k=0;k<best[f].width;k++)sum[k][f]+=U(best[f].start[k][f])*g.freq[r];
            }
        }
        evaluate(sum,w,out,c);
    }
    void validate(int i,int hi){
        auto* ctx=EVP_MD_CTX_new();
        check(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"digest");
        check(EVP_DigestUpdate(ctx,&x[i],size_t(hi-i+1)*sizeof(Wire))==1,"row");
        check(EVP_DigestUpdate(ctx,y.data()+i+1,size_t(hi-i)*sizeof(Wire))==1,"column");
        Hash a,b;
        unsigned l;
        check(EVP_DigestFinal_ex(ctx,a.data(),&l)==1&&l==32,"end");
        EVP_MD_CTX_free(ctx);
        check(bool(proof.read((char*)b.data(),32)),"proof truncated");
        if(a!=b){cerr<<"stage="<<i<<endl;throw runtime_error("race value mismatch");}
        for(int j=i;j<=hi;j++)stats.add(decisions[j]);
    }
    void stage(int i){
        int hi=g.against(i),w=g.width(i);
        while(maxPoint>24-g.options[i].far)vector<Key>().swap(g.data[maxPoint--]);
        auto& target=table[i];
        target.init(i+1,g.first[i],w);
        constexpr static Quad full={B,B,B,B};
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(int j=1;j<=hi;j++){
                Record& row=front[j];
                if(j<i){
                    auto& e=table[j];
                    if(i>e.finish){row[0][0]=UINT32_MAX;continue;}
                    auto p=e.slot(i);
                    for(int k=0;k<w;k++)row[k]=k<e.width?p[k]:zero;
                    for(int k=w;k<e.width;k++)verify(p[k]==zero,"record precision");
                }else{
                    decisions[j]={};
                    roll(i,w,[&](Key k)->Span{
                        if(!k)return {&full,1};
                        return {table[k].slot(j),table[k].width};
                    },row,decisions[j]);
                    toPublic(row,x[j],w);
                }
            }
            #pragma omp for schedule(static)
            for(int j=i+1;j<=hi;j++){
                Record other;
                roll(j,w,[&](Key k)->Span{
                    if(!k)return {&full,1};
                    verify(front[k][0][0]<=B,"expired");
                    return {front[k].data(),w};
                },other,decisions[j]);
                if(j<=target.finish)copy_n(other.begin(),w,target.slot(j));
                toPublic(other,y[j],w);
            }
        }
        validate(i,hi);
        for(auto [k,t]:g.shorten[i])table[k].trim(i+1,t);
        if(i%32==0||i==g.m)for(int k=1;k<=i;k++)table[k].trim(i+1,table[k].finish);
    }
};
}
int main(int argc,char**argv)try{
    if(argc!=3)throw invalid_argument("check_race_sweep n file.rows");
    int n=stoi(argv[1]);
    check(n>=1&&n<=6,"n");
    auto start=chrono::steady_clock::now();
    Audit replay(n,argv[2]);
    U pairs=0;
    for(int i=1;i<=replay.g.m;i++){
        replay.stage(i);
        pairs+=2*(replay.g.against(i)-i)+1;
        if(i%256==0||i==replay.g.m)cout<<"verified="<<i<<" pairs="<<pairs
            <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    check(replay.proof.peek()==EOF,"trailing proof data");
    auto c=replay.stats;
    cout<<"pairs="<<pairs<<" ordered="<<pairs*36<<" fields="<<4*pairs
        <<" strict_center_doubles="<<c.center<<" strict_redoubles="<<c.owned
        <<" strict_pass="<<c.pass<<" marginal_reply="<<c.tie<<" verified"<<endl;
}catch(const exception& e){cerr<<e.what()<<endl;return 1;}
