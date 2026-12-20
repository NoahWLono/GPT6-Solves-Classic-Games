// Independent exact audit of a frontier certificate. Uses the Python
// count-independent multiset graph. Evaluate the loss price 2-equity,
// seeking the largest price charged to the other player. Arithmetic is
// in 16-bit limbs, radix 6^6, with exact splitting across digit boundaries.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <openssl/evp.h>
#include <stdexcept>
#include <string>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>
using namespace std;
namespace {
using Limb=uint16_t;
using U=uint64_t;
using V=__uint128_t;
constexpr unsigned radix=46656,unit=1296,places=24;
using Price=array<Limb,places>;
using Canonical=array<uint32_t,places/2>;
struct Ticket{
    uint16_t a,b,k;
    uint8_t roll,type;
    bool operator==(const Ticket&)const=default;
};
static_assert(endian::native==endian::little&&sizeof(Ticket)==8&&sizeof(Canonical)==48);
void reject(const char*s){cerr<<s<<endl;abort();}
inline void demand(bool ok,const char*s){if(!ok)[[unlikely]]reject(s);}
template<class T>T readOne(istream& f){
    T x;
    if(!f.read((char*)&x,sizeof(x)))throw runtime_error("short input");
    return x;
}
struct Throw{int offset,count,weight;};
struct Game{
    int n;
    vector<int> far,finish,length;
    vector<array<Throw,21>> rolls;
    vector<Limb> children;
    explicit Game(string path){
        ifstream g(path,ios::binary);
        demand(readOne<unsigned>(g)==0x78695344,"graph magic");
        n=readOne<unsigned>(g);
        demand(2<=n&&n<=54264,"graph size");
        far.resize(n);finish.resize(n);length.resize(n);rolls.resize(n);
        for(int &m:far)m=readOne<uint8_t>(g);
        demand(far[0]==0,"all off");
        for(int i=1;i<n;++i){
            demand(far[i]>=1&&far[i]<=15,"active count");
            int r=0;
            for(int d=1;d<=6;++d)for(int e=d;e<=6;++e){
                int m=readOne<Limb>(g);
                demand(m>0,"empty");
                rolls[i][r++]={int(children.size()),m,d==e?1:2};
                for(int k=0;k<m;k++){
                    int j=readOne<Limb>(g);
                    demand(j<i&&(!k||j>children.back()),"DAG");
                    children.push_back(j);
                    finish[j]=i;
                    length[i]=max(length[i],length[j]+1);
                }
            }
            demand(length[i]<=33,"depth");
        }
        demand(g.peek()==EOF,"extra graph data");
    }
    int digits(int i)const{return (2*length[i])/3+1;}
};
// Column entries are loss prices for a future roller against an old
// opponent. Physically unmap whole pages once passed. A column ceases
// to be an input as soon as its last parent has been computed.
struct Stripe{
    Limb* ptr=nullptr;
    int at=0,span=0;
    size_t size=0;
    void allocate(int begin,int count,int w){
        demand(count>0&&w>=1&&w<=int(places),"stripe");
        at=begin;span=w;
        size=(size_t(count)*w*2+4095)/4096*4096;
        ptr=(Limb*)mmap(nullptr,size,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        demand(ptr!=MAP_FAILED,"stripe mmap");
        madvise(ptr,size,MADV_NOHUGEPAGE);
    }
    Limb *data(int i)const{return ptr+size_t(i-at)*span;}
    void shrink(int through,bool done){
        if(!ptr)return;
        size_t release=done?size:(size_t(through-at+1)/2048)*2048*span*2;
        if(release){
            demand(release<=size&&munmap(ptr,release)==0,"stripe munmap");
            size-=release;
            if(!size)ptr=nullptr;
            else{
                at+=int(release/(span*2));
                ptr=(Limb*)((uintptr_t)ptr+release);
            }
        }
    }
};
struct View{
    const Limb* p;int digits;
    int cmp(View b)const{
        for(int i=0;i<min(digits,b.digits);i++)
            if(p[i]!=b.p[i])return int(p[i])-b.p[i];
        for(int i=b.digits;i<digits;i++)if(p[i])return 1;
        for(int i=digits;i<b.digits;i++)if(b.p[i])return -1;
        return 0;
    }
    // ceil(loss * 36^(3*n - 1)). The complementary floor used in
    // the certificate thus differs by the same amount, with reversed sign.
    V upper(int n)const{
        V val=0;
        for(int i=0;i<n;i++)val=val*radix+(i<digits?p[i]:0);
        for(int i=n;i<digits;i++)if(p[i])return val+1;
        return val;
    }
};
// If two leading 16-bit digits (one per price) differ by two
// or more, their ceil projections are at least 36^9 apart.
// Keep one witness for the closest projected strict comparison.
struct Margin{
    U gap=101559956668416ULL; // 36^9
    int a=0,b=0,r=0,win=0,lose=0;
};
struct Stats {
    Margin margin;
    U ties=0;
    vector<Ticket> rare;
};
struct Row{
    vector<Price> price;
    vector<Canonical> result;
    vector<Stats> stats;
    explicit Row(int n):price(n),result(n),stats(n){}
};
struct Audit{
    const Game &g;
    vector<Stripe> store;
    Row a,b;
    U tied=0,exceptional=0,fine=0;
    Margin margin;
    ifstream proof,patch;
    Audit(const Game& game,string name):g(game),store(g.n),a(g.n),b(g.n),
        proof(name+".rows",ios::binary),patch(name+".exceptions",ios::binary){
        demand(proof&&patch&&sysconf(_SC_PAGESIZE)==4096,"input or page size");
        store[0].allocate(1,g.n-1,1);
        for(int i=1;i<g.n;i++)*store[0].data(i)=unit*(g.far[i]==15?4:3);
    }
    ~Audit(){for(auto &s:store)s.shrink(0,true);}
    // Complement after division. One digit p contributes floor(p/36)
    // to the same position and (p%36)*1296 to the following one.
    // Then normalize the exact result from low places to high.
    static void arithmetic(unsigned *sum,int w,Price& loss,Canonical& pos){
        demand(sum[w-1]%36==0,"fractional last digit");
        unsigned c=0,borrow=0;
        for(int t=w;t-->0;){
            unsigned s=sum[t]/36+(t?(sum[t-1]%36)*unit:0)+c;
            unsigned digit=s%radix;
            c=s/radix;
            if(t%2)pos[t/2]=digit;
            else pos[t/2]+=digit*radix;
            int x=int(t?0:4*unit)-int(digit)-int(borrow);
            borrow=x<0;
            loss[t]=x+(borrow?radix:0);
        }
        demand(!c&&!borrow,"range");
    }
    template<class Get>
    void eval(int own,int other,int w,Row &row,int j,Get value){
        unsigned total[places]={};
        auto &stats=row.stats[j];
        stats.ties=0;stats.rare.clear();stats.margin=Margin{};
        int r=0;
        for(const auto& t:g.rolls[own]){
            auto children=g.children.data()+t.offset;
            int best=children[0];
            View high=value(best);
            bool tie=false,inspect=false;
            for(int z=1;z<t.count;z++){
                View opt=value(children[z]);
                if(int(high.p[0])>int(opt.p[0])+1)continue;
                int order=opt.cmp(high);
                if(order>0){
                    inspect=opt.p[0]<=high.p[0]+1;
                    tie=false;high=opt;best=children[z];
                }else if(!order)tie=true;
                else inspect=true;
            }
            stats.ties+=tie;
            if(inspect){
                int category=0;
                for(int z=0;z<t.count;z++){
                    View v=value(children[z]);
                    if(v.p[0]+1<high.p[0]||v.cmp(high)==0)continue;
                    U gap=U(high.upper(4)-v.upper(4));
                    if(gap<stats.margin.gap)stats.margin={gap,own,other,r,best,children[z]};
                    if(gap<=4){
                        category=max(category,1);
                        if(high.upper(6)-v.upper(6)<=1)category=2;
                    }
                }
                if(category)stats.rare.push_back(Ticket{Limb(own),Limb(other),Limb(best),
                    uint8_t(r),uint8_t(category)});
            }
            demand(high.digits<=w,"oversized operand");
            for(int k=0;k<high.digits;k++)total[k]+=unsigned(high.p[k])*t.weight;
            r++;
        }
        row.result[j].fill(0);
        arithmetic(total,w,row.price[j],row.result[j]);
    }
    void accept(Stats& stats){
        tied+=stats.ties;
        if(stats.margin.gap<margin.gap)margin=stats.margin;
        for(auto &t:stats.rare){
            demand(readOne<Ticket>(patch)==t,"policy exception");
            exceptional++;fine+=t.type==2;
        }
    }
    void verify(int i,int n){
        auto *ctx=EVP_MD_CTX_new();
        demand(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"init");
        for(int side=0;side<2;side++){
            Row& work=side?b:a;
            demand(EVP_DigestUpdate(ctx,work.result.data()+i+side,
                (n-i-side)*sizeof(Canonical))==1,"hash");
            for(int j=i+side;j<n;j++)accept(work.stats[j]);
        }
        array<unsigned char,32> hash;unsigned len;
        demand(EVP_DigestFinal_ex(ctx,hash.data(),&len)==1&&len==32,"digest");
        EVP_MD_CTX_free(ctx);
        if(hash!=readOne<decltype(hash)>(proof)){
            cerr<<"row="<<i<<endl;
            reject("exact values do not match");
        }
    }
    void next(int i){
        int n=g.n,w=g.digits(i);
        bool save=g.finish[i]>i;
        if(save)store[i].allocate(i+1,n-1-i,w);
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(int j=0;j<n;j++){
                if(j>=i){
                    eval(i,j,w,a,j,[&](int k)->View{return {store[k].data(j),store[k].span};});
                }else if(g.finish[j]>i||j==0){
                    auto &stripe=store[j];
                    auto src=stripe.data(i);
                    for(int k=0;k<w;k++)a.price[j][k]=k<stripe.span?src[k]:0;
                    for(int k=w;k<stripe.span;k++)demand(!src[k],"truncated live digit");
                }
            }
            #pragma omp for schedule(dynamic,256)
            for(int j=i+1;j<n;j++){
                eval(j,i,w,b,j,[&](int k)->View{return {a.price[k].data(),w};});
                if(save)copy_n(b.price[j].begin(),w,store[i].data(j));
            }
        }
        verify(i,n);
        for(int k=1;k<i;k++)if(g.finish[k]==i||(i%128==0&&g.finish[k]>i))
            store[k].shrink(i,g.finish[k]==i);
    }
};
}
int main(int argc,char**argv)try{
    if(argc!=3)throw invalid_argument("check_precise graph prefix");
    Game g(argv[1]);Audit verify(g,argv[2]);
    auto start=chrono::steady_clock::now();
    U rows=0;
    for(int i=1;i<g.n;i++){
        verify.next(i);
        rows+=2*(g.n-i)-1;
        if(i%1024==0||i==g.n-1)
            cout<<"checked="<<i<<" boards="<<rows<<" tied="<<verify.tied
                <<" margin="<<verify.margin.gap<<" corrections="<<verify.exceptional<<" tiny="<<verify.fine
                <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
    demand(verify.patch.peek()==EOF&&verify.proof.peek()==EOF,"trailing");
    auto &m=verify.margin;
    cout<<"minimum_projection="<<m.gap<<" mover="<<m.a<<" other="<<m.b
        <<" roll="<<m.r<<" best="<<m.win<<" competitor="<<m.lose<<endl;
    cout<<"exact="<<rows<<" ordered="<<rows*36<<" verified"<<endl;
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
