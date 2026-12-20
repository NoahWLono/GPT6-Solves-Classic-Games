// Exact no-contact races on a full board, through six men left.
// Normalized prices are (1 + equity)/2 in [0,1]. Each pair includes
// cubeless, opponent-owned, center and self-owned, in that order.
#include "race_graph.hpp"
#include <bit>
#include <chrono>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <memory>
#include <openssl/evp.h>
#include <sys/mman.h>
#include <unistd.h>
namespace {
using namespace std;
using namespace racegame;
using Word=uint16_t;
using Band=array<Word,4>;
constexpr int B=46656,D=18;
using Value=array<Band,D>;
using Accum=array<array<unsigned,4>,D>;
using Hash=array<unsigned char,32>;
constexpr array<int,4> swapped={0,3,2,1};
static_assert(sizeof(Value)==144&&endian::native==endian::little);
[[noreturn]] void arithmeticError(const char* name){cerr<<name<<endl;abort();}
inline void guard(bool good,const char* name){if(!good)[[unlikely]]arithmeticError(name);}

struct View{
    const Band *p;int w;
    Word at(int k,int f)const{return k<w?p[k][f]:Word(0);}
    bool below(const View& b,int f)const{
        if(p[0][f]!=b.p[0][f])return p[0][f]<b.p[0][f];
        for(int k=1;k<max(w,b.w);k++){
            Word a1=at(k,f),b1=b.at(k,f);
            if(a1!=b1)return a1<b1;
        }
        return false;
    }
};
constexpr Band zero{};
struct Column{
    Band *mem=nullptr;
    Id origin=0,end=0;
    int w=0;
    size_t len=0,free=0;
    void init(Id i,Id hi,int width){
        origin=i+1;end=hi;w=width;
        if(i>=end)return;
        len=(size_t(hi-i)*w*sizeof(Band)+4095)/4096*4096;
        mem=(Band*)mmap(nullptr,len,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        ensure(mem!=MAP_FAILED,"column allocation");
        madvise(mem,len,MADV_NOHUGEPAGE);
    }
    Band* cell(Id j)const{
        guard(mem&&origin<=j&&j<=end,"column read outside lifetime");
        return mem+size_t(j-origin)*w;
    }
    View get(Id j)const{return {cell(j),w};}
    void bounds(Id lo,Id hi){
        if(!mem)return;
        ensure(hi<=end,"column regrew");
        end=hi;
        if(lo>end){
            ensure(!munmap(mem,len),"unmap");
            mem=nullptr;return;
        }
        auto page=[&](Id i){return size_t(i-origin)*w*sizeof(Band);};
        size_t next=(page(lo)/4096)*4096;
        size_t size=((page(hi+1)+4095)/4096)*4096;
        if(free<next)ensure(!madvise((char*)mem+free,next-free,MADV_DONTNEED),"drop prefix");
        free=next;
        if(size<len)ensure(!munmap((char*)mem+size,len-size),"drop tail");
        len=size;
    }
    ~Column(){if(mem&&mem!=MAP_FAILED)munmap(mem,len);}
};

// Divide by 36 before borrowing. An intermediate digit can exceed B.
// Weights use exactly 36 ordered outcomes.
inline Value finish(Accum& a,int w){
    Value result{};
    for(int f=0;f<4;f++){
        unsigned carry=0;
        for(int k=0;k<w;k++){
            unsigned z=a[k][swapped[f]]+carry*B;
            a[k][swapped[f]]=z/36;carry=z%36;
        }
        guard(!carry,"inexact chance node");
        for(int k=w-1;k>0;k--){
            unsigned z=a[k][swapped[f]]+carry;
            carry=(z+B-1)/B;
            result[k][f]=carry*B-z;
        }
        unsigned z=a[0][swapped[f]]+carry;
        guard(z<=B,"negative price");
        result[0][f]=B-z;
    }
    // A take doubles the original player's signed unit value. The
    // minimum with passing and the lower clipping are exact at the max.
    Word offer[D];
    int next=0;
    for(int k=w-1;k>0;k--){
        int x=2*result[k][1]+next;
        next=x/B;offer[k]=x%B;
    }
    int lead=2*result[0][1]+next-B/2;
    if(lead<0)return result;
    if(lead>=B){offer[0]=B;fill(offer+1,offer+w,0);}
    else offer[0]=lead;
    for(int f=2;f<4;f++){
        int k=0;
        while(k<w&&offer[k]==result[k][f])++k;
        if(k<w&&offer[k]>result[k][f])
            for(;k<w;k++)result[k][f]=offer[k];
    }
    return result;
}

struct Digest{
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    Digest(){ensure(ctx,"digest");}
    void start(){ensure(EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"digest init");}
    void add(const void* s,size_t n){ensure(EVP_DigestUpdate(ctx,s,n)==1,"digest add");}
    Hash done(){
        Hash out;unsigned size;
        ensure(EVP_DigestFinal_ex(ctx,out.data(),&size)==1&&size==32,"digest output");
        return out;
    }
    ~Digest(){EVP_MD_CTX_free(ctx);}
};
struct Stream{
    ofstream rows,dump;
    Digest sha;
    string path;
    bool full;
    Stream(string stem,bool binary):path(stem),full(binary){}
    void start(Id begin,U pairs){
        auto mode=ios::binary|(begin?ios::app:ios::trunc);
        auto open=[&](ofstream& f,string ext,U expected){
            string file=path+ext;
            if(begin){
                ensure(filesystem::file_size(file)>=expected,"committed output missing");
                filesystem::resize_file(file,expected);
            }
            f.open(file,mode);ensure(bool(f),"open output");
        };
        open(rows,".rows",32*U(begin));
        if(full)open(dump,".full",sizeof(Value)*pairs);
    }
    void write(const Value* x,const Value* y,Id len){
        auto put=[&](const Value* v,Id n){
            size_t bytes=size_t(n)*sizeof(Value);
            sha.add(v,bytes);if(full)dump.write((const char*)v,bytes);
        };
        sha.start();put(x,len);put(y,len-1);
        Hash h=sha.done();
        rows.write((const char*)h.data(),32);
        ensure(rows&&(!full||dump),"write output");
    }
    void flush(){
        rows.flush();if(full)dump.flush();ensure(rows&&(!full||dump),"flush output");
    }
};

struct Question{
    Id a,b;
    vector<Id> back;
    vector<bool> needed;
    int depth(int n)const{
        Order order(n);
        ensure(a&&b&&a<=order.size[23]&&b<=order.size[23]&&order.far(a)+order.far(b)<=24,
            "live separated sides required");
        return max(order.far(a),order.far(b));
    }
    // The union of the one-sided descendant cones is closed under all
    // dice. Compact it in the original order and replace the farthest
    // cut points by the counts actually retained in each prefix.
    void restrictTo(Graph& g){
        vector<bool> keep(g.last+1,false);
        needed.resize(g.last+1);
        keep[a]=keep[b]=true;
        for(int r=0;r<21;r++)for(Id k:g.endpoints(a,r))needed[k]=true;
        for(Id i=g.last;i>0;--i)if(keep[i])for(int r=0;r<21;r++)
            for(Id k:g.endpoints(i,r))keep[k]=true;
        ensure(keep[0],"no terminal in cone");
        vector<Id> index(g.last+1);
        back.push_back(0);
        array<Id,24> used{};
        for(Id i=1;i<=g.last;i++)if(keep[i]){
            Id j=index[i]=back.size();back.push_back(i);
            auto source=g.sides[i];
            auto& row=g.sides[j];row=source;
            auto& next=used[row.far];
            auto& pool=g.pool[row.far];
            row.ptr[0]=next;
            for(int r=0;r<21;r++){
                for(Id t=source.ptr[r];t<source.ptr[r+1];t++){
                    Id k=pool[t];
                    ensure(next<=t&&keep[k]&&index[k]<j,"cone topology");
                    pool[next++]=index[k];
                }
                row.ptr[r+1]=next;
            }
        }
        g.edges=0;
        for(int d=1;d<=23;d++){
            auto& buf=g.pool[d];buf.resize(used[d]);buf.shrink_to_fit();
            g.edges+=used[d];
            g.order.size[d]=upper_bound(back.begin(),back.end(),g.order.size[d])-back.begin()-1;
        }
        g.last=back.size()-1;g.sides.resize(back.size());g.order.limit=g.order.size[12];
        a=index[a];b=index[b];
        cerr<<"query stages="<<min(a,b)<<endl;
    }
    static void emit(int k,const Value& v){
        cout<<k;
        for(auto& digit:v)for(auto x:digit)cout<<' '<<x;
        cout<<'\n';
    }
    void report(Id i,Id hi,const vector<Value>& x,const vector<Value>& y)const{
        if(i==1&&needed[0])emit(0,Value{});
        if(i<b&&needed[back[i]])emit(back[i],y[b]);
        if(i==b)for(Id k=b;k<=hi;k++)if(needed[back[k]])emit(back[k],x[k]);
        if(i==min(a,b))emit(-1,a<=b?x[b]:y[a]);
    }
};
Graph construct(int n,Question* q){
    Graph g(n,q?q->depth(n):23);
    if(q)q->restrictTo(g);
    return g;
}
struct Solver{
    Graph graph;
    Schedule sc;
    vector<Column> col;
    vector<Value> x,y;
    int activeFar=23;
    U pairs=0;
    explicit Solver(int n,Question* q=nullptr):graph(construct(n,q)),sc(graph),col(sc.stages+1),
        x(graph.last+1),y(graph.last+1){
        ensure(n<=6&&sysconf(_SC_PAGESIZE)==4096,"size or page size");
        for(Id i=1;i<=sc.stages;i++)ensure(graph.width(i)<=D,"scale");
        cerr<<"sides="<<graph.last+1<<" stages="<<sc.stages<<" edges="<<graph.edges
            <<" uses="<<sc.uses<<endl;
    }
    template<bool forward>
    Value compute(Id i,Id j,int w)const{
        auto load=[&](Id k)->View{
            if(!k)return {&zero,1};
            if constexpr(forward)return col[k].get(j);
            else{
                guard(x[k][0][0]<=B,"missing child");
                return {x[k].data(),w};
            }
        };
        Id a=forward?i:j;
        Accum sum{};
        for(int r=0;r<21;r++){
            auto edges=graph.endpoints(a,r);
            View v=load(edges[0]);
            View best[4]={v,v,v,v};
            for(size_t t=1;t<edges.size();t++){
                v=load(edges[t]);
                for(int f=0;f<4;f++)if(v.below(best[f],f))best[f]=v;
            }
            for(int f=0;f<4;f++){
                guard(best[f].w<=w,"child scale");
                for(int k=0;k<best[f].w;k++)sum[k][f]+=best[f].p[k][f]*weight[r];
            }
        }
        return finish(sum,w);
    }
    void update(Id i,Id hi){
        int w=graph.width(i);
        while(activeFar>24-graph.sides[i].far)vector<Id>().swap(graph.pool[activeFar--]);
        col[i].init(i,sc.first[i],w);
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(Id j=1;j<=hi;j++){
                if(j>=i){x[j]=compute<true>(i,j,w);continue;}
                auto& a=col[j];
                if(a.end<i){x[j][0][0]=65535;continue;}
                auto p=a.cell(i);
                for(int k=0;k<w;k++)x[j][k]=k<a.w?p[k]:zero;
                for(int k=w;k<a.w;k++)guard(p[k]==zero,"truncated child");
            }
            #pragma omp for schedule(dynamic,128)
            for(Id j=i+1;j<=hi;j++){
                y[j]=compute<false>(i,j,w);
                if(j<=col[i].end)copy_n(y[j].data(),w,col[i].cell(j));
            }
        }
        pairs+=2*(hi-i)+1;
        for(auto [k,t]:sc.advance[i])col[k].bounds(i+1,t);
        if(i%32==0||i==sc.stages)
            for(Id k=1;k<=i;k++)col[k].bounds(i+1,col[k].end);
    }
    // Checkpoint only the live suffixes. Rebuild the topology on restore.
    Id snapshot(Stream& out,Id stage,bool resume);
};

Id Solver::snapshot(Stream& out,Id stage,bool resume){
    string path=out.path+".state";
    fstream file(resume?path:path+".tmp",ios::binary|(resume?ios::in:(ios::out|ios::trunc)));
    ensure(bool(file),"checkpoint");
    Digest d;
    d.start();
    auto move=[&](void* p,size_t n){
        if(resume)file.read((char*)p,n);else file.write((const char*)p,n);
        ensure(bool(file),"snapshot I/O");d.add(p,n);
    };
    constexpr U magic=0x315343365244;
    array<U,5> header={magic,U(graph.order.n),stage,pairs,U(out.full)};
    move(header.data(),sizeof(header));
    ensure(header[0]==magic&&header[1]==U(graph.order.n)&&header[2]>0&&
        header[2]<sc.stages&&header[4]==U(out.full),"snapshot parameters");
    stage=header[2];
    U count=0;
    auto lasts=sc.first;
    for(Id i=1;i<=stage;++i){
        count+=2*(graph.order.end(i)-i)+1;
        for(auto [k,t]:sc.advance[i])lasts[k]=t;
    }
    ensure(header[3]==count,"snapshot pair count");
    pairs=count;
    for(Id k=1;k<=stage;k++)if(lasts[k]>stage){
        auto& a=col[k];
        if(resume)a.init(stage,lasts[k],graph.width(k));
        ensure(a.end==lasts[k],"snapshot column");
        move(a.cell(stage+1),size_t(lasts[k]-stage)*a.w*sizeof(Band));
    }
    auto sum=d.done();
    if(resume){
        Hash stored;
        file.read((char*)stored.data(),32);
        ensure(file&&stored==sum&&file.peek()==EOF,"checkpoint integrity");
    }else{
        file.write((const char*)sum.data(),32);file.close();
        ensure(bool(file),"save snapshot");
        filesystem::rename(path+".tmp",path);
    }
    return stage;
}
}
int main(int argc,char**argv)try{
    if(argc<3)throw invalid_argument("race_sweep n prefix [dump] [stop=i] [resume]");
    int n=stoi(argv[1]);
    ensure(1<=n&&n<=6,"expected 1..6 checkers left");
    if(string(argv[2])=="--query"){
        ensure(argc==5,"--query mover opponent");
        auto readID=[](const char* s){
            unsigned long x=stoul(s);ensure(x<=numeric_limits<Id>::max(),"query ID");
            return Id(x);
        };
        Question q{readID(argv[3]),readID(argv[4]),{},{}};
        Solver game(n,&q);
        for(Id i=1;i<=min(q.a,q.b);++i){
            Id hi=game.graph.order.end(i);
            game.update(i,hi);
            q.report(i,hi,game.x,game.y);
        }
        return 0;
    }
    bool dump=false,resume=false;
    Id stop=0;
    for(int i=3;i<argc;i++){
        string s(argv[i]);
        if(s=="dump")dump=true;
        else if(s=="resume")resume=true;
        else if(s.starts_with("stop="))stop=stoul(s.substr(5));
        else throw invalid_argument("option");
    }
    auto start=chrono::steady_clock::now();
    Solver game(n);
    Stream out(argv[2],dump);
    Id from=resume?game.snapshot(out,0,true):0;
    ensure(!stop||(from<stop&&stop<game.sc.stages),"invalid stop");
    out.start(from,game.pairs);
    if(from)cout<<"resume="<<from<<" pairs="<<game.pairs<<endl;
    for(Id i=from+1;i<=game.sc.stages;++i){
        Id hi=game.graph.order.end(i);
        game.update(i,hi);
        out.write(&game.x[i],game.y.data()+i+1,hi-i+1);
        if(i%256==0||i==game.sc.stages||i==stop||i==game.graph.order.size[game.graph.sides[i].far])
            cout<<"stage="<<i<<" pairs="<<game.pairs<<" far="<<game.graph.sides[i].far
                <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        if(stop&&i==stop){
            out.flush();game.snapshot(out,i,false);cout<<"checkpoint"<<endl;return 0;
        }
    }
    out.flush();
    cout<<"pairs="<<game.pairs<<" fields="<<4*game.pairs<<" denominator=36^54"<<endl;
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
