// Independent arithmetic and policy replay of the two-pass home cube
// calculation. Python supplies a graph of tuple moves. This pass stores
// losses, maximizes their minima in roller coordinates, normalizes total
// prices in radix 36^6 before exact long division and reconstructs every
// discarded-offer ceiling. The stripe cache and wire formats are shared.
#include "pricebook.hpp"
#include <chrono>
namespace {
using namespace stripe;
constexpr U base=U(radix)*radix;
constexpr U one=U(unit)*radix;

template<class T>T read(istream& f){
    T t{};require(bool(f.read((char*)&t,sizeof(t))),"graph EOF");return t;
}
struct Input{
    int n;
    vector<Edges> e;
    vector<int> h,men;
    Input(string path,int limit){
        ifstream f(path,ios::binary);
        require(read<uint32_t>(f)==0x78695344,"graph signature");
        n=read<uint32_t>(f);
        int size=1;
        for(int k=1;k<=6;k++)size=size*(limit+k)/k;
        require(n==size,"wrong checker limit");
        e.resize(n);h.resize(n);men.resize(n);
        for(int i=0;i<n;i++){
            men[i]=read<uint8_t>(f);
            require(men[i]<=limit&&bool(i)==bool(men[i]),"active count");
        }
        for(int i=1;i<n;i++){
            for(auto &r:e[i]){
                r.resize(read<uint16_t>(f));require(r.size(),"empty roll");
                int last=-1;
                for(auto &k:r){
                    k=read<Id>(f);require(k<i&&k>last,"graph order");
                    h[i]=max(h[i],1+h[k]);last=k;
                }
            }
            require(h[i]<=33,"graph height");
        }
        require(f.peek()==EOF,"extra graph bytes");
    }
};
struct M{
    const Word *v;
    int n;
    int operator[](int j)const{return j<n?v[j]:0;}
    bool larger(M y)const{
        for(int i=0;i<max(n,y.n);i++){
            if((*this)[i]!=y[i])return (*this)[i]>y[i];
        }
        return false;
    }
    void charge(U *total,unsigned k)const{
        int i=0;
        for(;i+1<n;i+=2)total[i/2]+=(U(v[i])*radix+v[i+1])*k;
        if(i<n)total[i/2]+=U(v[i])*radix*k;
    }
};
inline Price divide(U* sum,int w){
    int z=(w+1)/2;
    for(int i=z;i-->1;){
        sum[i-1]+=sum[i]/base;
        sum[i]%=base;
    }
    Price price{};
    U carry=0;
    for(int k=0;k<z;k++){
        U v=carry*base+sum[k],q=v/36;
        carry=v%36;
        require(q<base,"carry overflow");
        price[2*k]=q/radix;price[2*k+1]=q%radix;
    }
    require(!carry&&(!(w&1)||price[w]==0),"inexact quotient");
    return price;
}
inline Price loss(const Price& t,int w){
    Price l{};int borrow=0;
    for(int i=w;i-->0;){
        int digit=(i==0?4*unit:0)-t[i]-borrow;
        borrow=digit<0;l[i]=digit+borrow*radix;
    }
    require(!borrow,"out of range");return l;
}
inline Price take(const Price& t,int w){
    // Recover min(3,max(0,2t-2)) with 32-bit digits. Defer
    // comparison with the pass price until after multiplication.
    Price doubled{};
    U carry=0;
    for(int k=(w+1)/2;k-->0;){
        U p=U(t[2*k])*radix+t[2*k+1];
        p=p*2+carry;carry=p/base;p%=base;
        doubled[2*k]=p/radix;doubled[2*k+1]=p%radix;
    }
    require(carry==0,"double overflow");
    if(doubled[0]<2*unit)return {};
    doubled[0]-=2*unit;
    if(doubled[0]>=3*unit)return Price{3*unit};
    return doubled;
}
unsigned ceiling(const Price& d){
    unsigned q=(U(d[0])*radix+d[1])*64/one;
    // Exact price of q/64. The first two limbs suffice for a grid point.
    auto bound=one*q/64;
    Price v{Word(bound/radix),Word(bound%radix)};
    return q+(v<d);
}
struct Row{
    vector<Pair> price,neg;
    vector<uint8_t> decisions;
    vector<Price> offered;
    Row(int n):price(n),neg(n),decisions(n),offered(n){}
};
struct Counters{
    U doubles[2]={},passes=0,indifferent=0,excluded=0,identical=0;
};
struct Check{
    const Config& cf;
    const Input& g;
    int n;
    Schedule schedule;
    Cache stripes;
    Row forward,reverse;
    Mask filter;
    Section journal;
    ifstream expected,book;
    ofstream newbook;
    RowHash digest;
    Counters stat;
    Check(const Config& conf,const Input& graph):cf(conf),g(graph),n(g.n),
        schedule(g.e,g.h),stripes(schedule,cf.cap,cf.dir),forward(n),reverse(n),
        filter(cf.mask,n),journal(n),expected(cf.base()+".rows",ios::binary){
        require(bool(expected),"no row hashes");
        if(cf.center){
            book.open(cf.path+".replay",ios::binary);
            require(bool(book),"run ownership replay first");
        }else{
            newbook.open(cf.path+".replay",ios::binary);
            require(bool(newbook),"cannot write price replay");
        }
        for(int j=1;j<n;j++){
            auto p=stripes.c[0].get(j);
            p[0]=g.men[j]==cf.men?4*unit:3*unit;
            p[1]=cf.center?3*unit:p[0];
        }
    }
    template<class Get>
    void eval(int own,int other,int w,Get get,Row &row,int at,const Offer& o){
        U total[2][maxw/2]={};
        int r=0;
        for(int d=1;d<=6;d++)for(int e=d;e<=6;e++){
            auto &ids=g.e[own][r++];
            auto best=get(ids[0]);
            for(size_t j=1;j<ids.size();j++){
                auto x=get(ids[j]);
                for(int l=0;l<2;l++)
                    if(x[l].v[0]>best[l].v[0]||
                      (x[l].v[0]==best[l].v[0]&&x[l].larger(best[l])))best[l]=x[l];
            }
            for(int l=0;l<2;l++)best[l].charge(total[l],d==e?1:2);
        }
        auto &p=row.price[at];
        p[0]=divide(total[cf.center?0:1],w);
        p[1]=divide(total[cf.center?1:0],w);
        uint8_t flags=0;
        if(!cf.center){
            auto t=take(p[0],w);
            row.offered[at]=t;
            if(p[1]<t){flags|=2;p[1]=t;}
        }else{
            for(int j=0;j<2;j++){
                if(o.type<=192){
                    // A dropped price must be no higher than rolling.
                    U top=U(p[j][0])*radix+p[j][1];
                    if(top*64<one*o.type){
                        cerr<<"bad omitted offer "<<own<<" "<<other<<" field "<<j<<endl;
                        fail("inferior strategy");
                    }
                }else{
                    Price t=o.type==cash?Price{3*unit}:o.d;
                    if(p[j]<t){flags|=1<<j;p[j]=t;}
                }
            }
        }
        row.decisions[at]=flags;
        for(int j=0;j<2;j++)row.neg[at][j]=loss(p[j],w);
    }
    void boundary(const Price &d,const Price &roller){
        bool keep=filter.bit();
        if(roller>Price{5*unit/2})stat.passes++;
        if(roller==Price{5*unit/2})stat.indifferent++;
        if(d==Price{3*unit})journal.put(cash);
        else if(d==Price{})journal.put(0);
        else if(keep)journal.put(d);
        else{
            unsigned q=ceiling(d);
            require(q<=192,"bad ceiling");
            U x=one*q/64;
            require(d<=Price{Word(x/radix),Word(x%radix)},"bad bound");
            journal.put(q);
        }
    }
    void record(int start,Row &r){
        digest.add(r.price.data()+start,size_t(n-start)*sizeof(Pair));
        for(int k=start;k<n;k++){
            auto &p=r.price[k];
            for(int l=0;l<2;l++)stat.doubles[l]+=(r.decisions[k]>>l)&1;
            stat.identical+=p[0]==p[1];
            if(!cf.center)boundary(r.offered[k],p[0]);
        }
    }
    void verify(int i){
        int w=schedule.widths[i];
        stripes.begin(i);
        if(cf.center){
            journal.read(book,i);
            for(int j=0;j<2*(n-i)-1;j++)stat.excluded+=journal.codes[j]<=192;
        }else journal.clear();
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(int j=0;j<n;j++){
                if(j<i){
                    if(!j||schedule.last[j]>i){
                        auto &col=stripes.c[j];
                        auto p=col.get(i);
                        forward.neg[j]={};
                        for(int l=0;l<2;l++){
                            for(int k=0;k<col.w;k++){
                                if(k<w)forward.neg[j][l][k]=p[k];
                                else require(!p[k],"dropped nonzero");
                            }
                            p+=col.w;
                        }
                    }
                }else{
                    auto get=[&](int k){
                        auto &c=stripes.c[k];
                        auto p=c.get(j);return array<M,2>{M{p,c.w},M{p+c.w,c.w}};
                    };
                    eval(i,j,w,get,forward,j,journal.left[j]);
                }
            }
            #pragma omp for schedule(dynamic,128)
            for(int j=i+1;j<n;j++){
                auto get=[&](int k){
                    auto &t=forward.neg[k];return array<M,2>{M{t[0].data(),w},M{t[1].data(),w}};
                };
                eval(j,i,w,get,reverse,j,journal.right[j]);
                if(schedule.first[i]){
                    auto p=stripes.c[i].get(j);
                    for(auto &z:reverse.neg[j]){memcpy(p,z.data(),2*w);p+=w;}
                }
            }
        }
        stripes.end(i);
        digest.start();
        record(i,forward);record(i+1,reverse);
        if(!cf.center)journal.write(newbook,i);
        digest.add(journal.codes.data(),journal.codes.size());
        if(digest.finish()!=read<Hash>(expected)){
            cerr<<"failed row "<<i<<endl;fail("price or offer mismatch");
        }
    }
    void run(){
        auto start=chrono::steady_clock::now();
        for(int i=1;i<n;i++){
            verify(i);
            if(i%512==0||i==n-1){
                cout<<"row="<<i<<" pairs="<<before(i+1,n)<<" disk="<<stripes.disk
                    <<" live="<<stripes.ram<<" checks="<<stat.excluded
                    <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
            }
        }
        stripes.close();
        require(expected.peek()==EOF,"extra proof");
        if(cf.center)require(book.peek()==EOF,"extra price replay");
        else{
            filter.close();newbook.close();
            require(bool(newbook),"write replay");
            cout<<"pass="<<stat.passes<<" equals="<<stat.indifferent<<endl;
        }
        cout<<"double_strict="<<stat.doubles[0]<<","<<stat.doubles[1]<<" same="<<stat.identical
            <<" skipped_proved="<<stat.excluded<<endl;
        cout<<"fields="<<2*before(n,n)<<" ordered="<<72*before(n,n)
            <<" disk_peak="<<stripes.peak<<" verified"<<endl;
    }
};
}
int main(int argc,char**argv)try{
    Config config(argc,argv,true);
    Scratch scratch(config.dir);
    Input graph(argv[5],config.n);
    Check check(config,graph);
    check.run();
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
