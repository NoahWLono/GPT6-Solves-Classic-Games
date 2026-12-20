// Exact cubeless two-sided home sweep, up to the full 15 against 15.
// X(a,b) = 2 + signed equity to a on roll. Rows and columns are emitted
// together. Only the dependency frontier survives between iterations.
#include "bear.hpp"
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <filesystem>
#include <limits>
#include <openssl/evp.h>
#include <string>
#include <sys/mman.h>
#include <unistd.h>

namespace {
using namespace bg;
using namespace std;
using W=uint32_t;
using U=uint64_t;
constexpr int L=12;
constexpr W B=2176782336u,F=60466176u; // 36^6, 36^5
constexpr int D=6*L-1;
constexpr int cache=128;
static_assert(U(36)*F==B && endian::native==endian::little);
using Num=array<W,L>;
static_assert(sizeof(Num)==48);
using Sum=array<U,L>;
[[noreturn]] void fail(const char*s){cerr<<s<<endl;abort();}
inline void need(bool ok,const char*s){if(!ok)[[unlikely]]fail(s);}
int width(int depth){return depth/3+1;}
constexpr int weightTable[21]={1,2,2,2,2,2,1,2,2,2,2,1,2,2,2,1,2,2,1,2,1};

struct Ref {
    const W *p;
    int n;
    W at(int k)const{return k<n?p[k]:0;}
    U leading()const{return U(p[0])*B+at(1);}
};
inline int compare(Ref a,Ref b){
    if(a.p[0]!=b.p[0])return a.p[0]<b.p[0]?-1:1;
    for(int l=1;l<max(a.n,b.n);l++){
        auto x=a.at(l),y=b.at(l);
        if(x!=y)return x<y?-1:1;
    }
    return 0;
}
inline bool better(Ref a,Ref b,bool &close){
    auto x=a.p[0],y=b.p[0];
    if(x+1<y)return true;
    if(y+1<x)return false;
    int c=compare(a,b);
    if(c){
        U h=a.leading(),k=b.leading();
        if(h+4>=k&&k+4>=h)close=true;
    }
    return c<0;
}
// Exceptions at Q=2^61, with a subclass for Q=2^96. Distinguish
// equal exact equities from strict comparisons below the grid.
inline int risk(Ref a,Ref b){
    if(a.p[0]>b.p[0]+1)return 0;
    U h=a.leading(),k=b.leading();
    if(h>k+4||compare(a,b)==0)return 0;
    if(h>k+1)return 1;
    return (h-k)*B+a.at(2)<=U(b.at(2))+1?2:1;
}
struct Alert {
    W mask;
    array<Id,21> optimum;
    W tiny;
};
struct Ticket{Id a,b,id;uint8_t roll,level;};
static_assert(sizeof(Ticket)==8);
inline void accumulate(Sum& s,Ref x,int w){
    for(int j=0;j<x.n;j++)s[j]+=U(x.p[j])*w;
}
inline Num finish(Sum& s,int n){
    // Compute 36 * (4 - mean). Carry using radix B, then divide by 36.
    U borrow=0;
    for(int l=n-1;l>0;l--){
        U t=s[l]+borrow;
        borrow=(t+B-1)/B;
        s[l]=borrow*B-t;
    }
    need(s[0]+borrow<=144ULL*F,"negative value");
    s[0]=144ULL*F-s[0]-borrow;
    Num out{};
    U rem=0;
    for(int l=0;l<n;l++){
        U t=rem*B+s[l];
        out[l]=t/36;
        rem=t%36;
    }
    need(!rem&&out[0]<=4*F,"inexact division or range");
    return out;
}
struct Column {
    W *mem=nullptr;
    int start=0,width=0;
    size_t bytes=0,dropped=0;
    W* get(int i)const{return mem+size_t(i-start)*width;}
    void create(int j,int n,int w){
        start=j+1;width=w;
        bytes=(size_t(n-start)*w*sizeof(W)+4095)/4096*4096;
        if(!bytes)return;
        mem=(W*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        need(mem!=MAP_FAILED,"allocate column");
        madvise(mem,bytes,MADV_NOHUGEPAGE);
    }
    void discard(int through){
        if(!mem||through<start)return;
        size_t n=size_t(through+1-start)*width*sizeof(W)/4096*4096;
        if(n>dropped){
            need(n<=bytes&&madvise((char*)mem+dropped,n-dropped,MADV_DONTNEED)==0,"discard");
            dropped=n;
        }
    }
    void release(){
        if(mem){need(munmap(mem,bytes)==0,"unmap");mem=nullptr;}
    }
};
struct Stream{
    ofstream hashes,tickets,dump;
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    U count=0,tiny=0;
    int level;
    Stream(string name,bool raw,int filter,bool resume):level(filter){
        auto mode=ios::binary|(resume?ios::app:ios::trunc);
        hashes.open(name+".rows",mode);tickets.open(name+".exceptions",mode);
        if(raw)dump.open(name+".full",mode);
        need(hashes&&tickets&&(!raw||dump)&&ctx,"output");
    }
    void digest(const Num*x,int n){
        auto bytes=size_t(n)*sizeof(Num);
        need(EVP_DigestUpdate(ctx,x,bytes)==1,"digest");
        if(dump.is_open())dump.write((const char*)x,bytes);
    }
    void row(int i,int n,const vector<Num>&x,const vector<Num>&y,
             const vector<Alert>&sx,const vector<Alert>&sy){
        need(EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"hash");
        digest(&x[i],n-i);digest(y.data()+i+1,n-i-1);
        unsigned char hash[32];unsigned len=0;
        need(EVP_DigestFinal_ex(ctx,hash,&len)==1&&len==32,"final hash");
        hashes.write((const char*)hash,32);
        auto record=[&](int a,int b,const Alert &s){
            for(unsigned m=s.mask;m;m&=m-1){
                int k=countr_zero(m);
                bool small=s.tiny&(1u<<k);
                count++;tiny+=small;
                if(level<=1+int(small)){
                    Ticket t{Id(a),Id(b),s.optimum[k],uint8_t(k),uint8_t(1+small)};
                    tickets.write((const char*)&t,sizeof(t));
                }
            }
        };
        for(int j=i;j<n;j++)if(sx[j].mask)record(i,j,sx[j]);
        for(int j=i+1;j<n;j++)if(sy[j].mask)record(j,i,sy[j]);
        need(hashes&&tickets&&(!dump.is_open()||dump),"write results");
    }
    void flush(){
        hashes.flush();tickets.flush();
        if(dump.is_open())dump.flush();
        need(hashes&&tickets&&(!dump.is_open()||dump),"flush results");
    }
    ~Stream(){EVP_MD_CTX_free(ctx);}
};
struct Plan {
    vector<int> depth,last,offset;
    vector<Id> edges;
    vector<vector<int>> retire;
    vector<Column> cols;
    vector<Num> x,y;
    vector<Alert> sx,sy;
    int n;
    explicit Plan(const Graph&g):depth(g.depth),last(depth.size()),offset(depth.size()),
        retire(depth.size()),cols(depth.size()),x(depth.size()),y(depth.size()),
        sx(depth.size()),sy(depth.size()),n(depth.size()){
        need(sysconf(_SC_PAGESIZE)==4096&&width(g.height)<=L,"platform or height");
        cols[0].create(0,n,1);
        edges.reserve(g.edges+21*n);
        for(int i=1;i<n;i++){
            *cols[0].get(i)=g.men[i]==15?0:F;
            offset[i]=edges.size();
            for(auto &r:g.next[i]){
                need(!r.empty()&&r.size()<65536,"list");
                edges.push_back(Id(r.size()));
                for(int k:r){last[k]=i;edges.push_back(k);}
            }
        }
        for(int i=1;i<n;i++)if(last[i])retire[last[i]].push_back(i);
    }
    ~Plan(){for(auto &c:cols)c.release();}
    template<bool forward> Num evaluate(int i,int j,int nlimb,Alert& alert)const{
        auto value=[&](Id k)->Ref{
            if constexpr(forward){
                auto &c=cols[k];
                return {c.get(j),c.width};
            }else return {x[k].data(),nlimb};
        };
        const Id *p=edges.data()+offset[forward?i:j];
        Sum sum{};
        W marked=0,small=0;
        for(int k=0;k<21;k++){
            const Id* end=p+1+*p;
            const Id* begin=++p;
            Id best=*p++;
            Ref chosen=value(best);
            bool close=false;
            while(p<end){
                Id t=*p++;
                Ref v=value(t);
                if(better(v,chosen,close)){best=t;chosen=v;}
            }
            accumulate(sum,chosen,weightTable[k]);
            if(close){
                int h=0;
                for(auto q=begin;q<end;q++)h=max(h,risk(value(*q),chosen));
                if(h){
                    marked|=1u<<k;
                    if(h==2)small|=1u<<k;
                    alert.optimum[k]=best;
                }
            }
        }
        alert.mask=marked;alert.tiny=small;
        return finish(sum,nlimb);
    }
    void advance(int i,Stream* s){
        int w=width(depth[i]);
        if(last[i])cols[i].create(i,n,w);
        x[0][0]=*cols[0].get(i);
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(int j=1;j<i;j++)if(last[j]>i){
                auto &c=cols[j];
                W *t=c.get(i);
                int a=min(c.width,w);
                copy_n(t,a,x[j].begin());
                fill(x[j].begin()+a,x[j].begin()+w,0);
                for(int k=w;k<c.width;k++)need(!t[k],"excess precision");
            }
            #pragma omp for schedule(static)
            for(int j=i;j<n;j++)x[j]=evaluate<true>(i,j,w,sx[j]);
            #pragma omp for schedule(dynamic,256)
            for(int j=i+1;j<n;j++){
                y[j]=evaluate<false>(i,j,w,sy[j]);
                if(last[i])copy_n(y[j].begin(),w,cols[i].get(j));
            }
        }
        if(s)s->row(i,n,x,y,sx,sy);
        for(int k:retire[i])cols[k].release();
        if(i%cache==0)for(int k=1;k<i;k++)cols[k].discard(i);
    }
};
}
namespace {
// Retain the union of the two one-sided descendant cones. Use original
// IDs in the answer. Endpoint values X(b,k) are emitted as they pass the
// diagonal. A caller can then recover every tied optimum for every roll.
void query(Graph&g,int a,int b){
    int n=g.boards.size();
    if(a<=0||b<=0||a>=n||b>=n)throw invalid_argument("query board number");
    vector<char> keep(n),report(n);
    for(auto &r:g.next[a])for(Id k:r)report[k]=true;
    // Prioritize the smaller descendant set. It is an order ideal, so
    // moving it before all other IDs preserves the strict topological order.
    // At most 2*min(|A|,|B|)*|A union B| directed pairs will be needed.
    keep[a]|=1;keep[b]|=2;
    int left=0,right=0;
    for(int j=n-1;j>0;j--)if(keep[j]){
        left+=bool(keep[j]&1);right+=bool(keep[j]&2);
        for(auto &r:g.next[j])for(Id k:r)keep[k]|=keep[j];
    }
    const int first=left<=right?1:2;
    vector<Id> id(n),original;
    vector<Board> boards;
    vector<int> men,depth;
    vector<Edges> edges;
    for(int priority:{1,0})for(int j=0;j<n;j++)if(keep[j]&&bool(keep[j]&first)==priority){
        id[j]=original.size();
        original.push_back(j);
        boards.push_back(g.boards[j]);men.push_back(g.men[j]);depth.push_back(g.depth[j]);
        edges.push_back(move(g.next[j]));
        for(auto &r:edges.back())for(Id &k:r){
            need(keep[k]&&id[k]<id[j],"query topology");
            k=id[k];
        }
    }
    n=original.size();
    g.boards=move(boards);g.next=move(edges);g.men=move(men);g.depth=move(depth);
    a=id[a];b=id[b];
    Plan plan(g);
    cerr<<"descendant sides="<<n<<" rows needed="<<min(a,b)<<endl;
    auto show=[](int j,const Num& x){
        cout<<j;
        for(auto w:x)cout<<' '<<w;
        cout<<'\n';
    };
    // Column zero is terminal. Other records are exact signed values
    // shifted by two, as in the full stream.
    if(report[0]){
        Num terminal{};
        terminal[0]=*plan.cols[0].get(b);
        show(0,terminal);
    }
    for(int i=1;i<=min(a,b);i++){
        plan.advance(i,nullptr);
        if(i<b&&report[original[i]])show(original[i],plan.y[b]);
        if(i==b)for(int k=b;k<n;k++)if(report[original[k]])show(original[k],plan.x[k]);
    }
    show(-1,a<=b?plan.x[b]:plan.y[a]);
}
using Header=array<U,9>;
constexpr U tag=0x445336506f696e74ULL;
void transfer(Plan& plan,Header& h,const string& name,bool load){
    string file=name+".state";
    ifstream f;ofstream out;
    if(load)f.open(file,ios::binary);
    else out.open(file+".tmp",ios::binary);
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    need(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"checkpoint hash");
    auto io=[&](void *p,size_t size){
        if(load)need(bool(f.read((char*)p,size)),"checkpoint read");
        else need(bool(out.write((char*)p,size)),"checkpoint write");
        need(EVP_DigestUpdate(ctx,p,size)==1,"checkpoint update");
    };
    auto expected=h;
    io(h.data(),sizeof(h));
    for(int j=0;j<4;j++)need(h[j]==expected[j],"incompatible checkpoint");
    int i=int(h[4]),n=plan.n;
    need(i>0&&h[4]<U(n-1),"checkpoint position");
    for(int k=1;k<=i;k++)if(plan.last[k]>i){
        auto &c=plan.cols[k];
        if(load){
            c.create(k,n,width(plan.depth[k]));
            c.dropped=size_t(i-k)*c.width*sizeof(W)/4096*4096;
        }
        io(c.get(i+1),size_t(n-i-1)*c.width*sizeof(W));
    }
    unsigned char digest[32],old[32];unsigned len=0;
    need(EVP_DigestFinal_ex(ctx,digest,&len)==1&&len==32,"snapshot digest");
    EVP_MD_CTX_free(ctx);
    if(load){
        need(bool(f.read((char*)old,32))&&!memcmp(digest,old,32)&&f.peek()==EOF,"checkpoint checksum");
        auto truncate=[&](string suffix,U bytes){
            auto path=name+suffix;
            need(filesystem::file_size(path)>=bytes,"missing output prefix");
            filesystem::resize_file(path,bytes);
        };
        truncate(".rows",U(i)*32);
        truncate(".exceptions",h[7]);
        if(h[3])truncate(".full",h[8]*sizeof(Num));
    }else{
        out.write((char*)digest,32);out.close();
        need(out&&!rename((file+".tmp").c_str(),file.c_str()),"snapshot final");
    }
}
}
int main(int argc,char**argv)try{
    if(argc<3)throw invalid_argument("precise n prefix [level=1] [dump] [stop=I] [resume]");
    auto start=chrono::steady_clock::now();
    int level=1,stop=0;
    bool dump=false,resume=false;
    for(int k=3;string_view(argv[2])!="--query"&&k<argc;k++){
        string arg=argv[k];
        if(arg=="dump")dump=true;
        else if(arg=="resume")resume=true;
        else if(arg.starts_with("stop="))stop=stoi(arg.substr(5));
        else if(arg.size()==1&&arg>="1"&&arg<="3")level=stoi(arg);
        else throw invalid_argument("option");
    }
    Graph g(stoi(argv[1]));
    if(string(argv[2])=="--query"){
        if(argc!=5)throw invalid_argument("precise n --query own other");
        query(g,stoi(argv[3]),stoi(argv[4]));
        return 0;
    }
    Plan p(g);
    Header h{tag,U(p.n),U(level),U(dump),0,0,0,0,0};
    if(resume)transfer(p,h,argv[2],true);
    if(stop&&(stop<=int(h[4])||stop>=p.n-1))throw invalid_argument("stop index");
    Stream s(argv[2],dump,level,resume);
    U pairs=h[8];
    s.count=h[5];s.tiny=h[6];
    if(resume)cout<<"resume after="<<h[4]<<" pairs="<<pairs<<endl;
    for(int i=h[4]+1;i<p.n;i++){
        p.advance(i,&s);
        pairs+=2*(p.n-i)-1;
        if(i%512==0||i+1==p.n||stop==i){
            s.flush();
            double secs=chrono::duration<double>(chrono::steady_clock::now()-start).count();
            cout<<"row="<<i<<" pairs="<<pairs<<" marked="<<s.count<<" tiny="<<s.tiny
                <<" seconds="<<secs<<endl;
            if(stop==i){
                h[4]=i;h[5]=s.count;h[6]=s.tiny;h[7]=U(s.tickets.tellp());h[8]=pairs;
                transfer(p,h,argv[2],false);
                cout<<"checkpoint written"<<endl;return 0;
            }
        }
    }
    cout<<"exact="<<pairs<<" choices="<<pairs*21<<" ordered="<<pairs*36
        <<" shift=2 denominator=36^"<<D<<" level="<<level<<endl;
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
