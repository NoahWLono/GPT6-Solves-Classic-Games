// Lossless regeneration of the two DSF2 grids. Keep the old endpoint
// only at bar and reversed-pass positions. In every other dependency
// both bars are empty and the total pip count decreases. The width
// converts the exact last update back to the old endpoint. A SHA-256
// match and the independent policy checker are still required.
#include "factor_men.hpp"
#include <atomic>
#include <cstdio>
#include <iomanip>
#include <openssl/evp.h>
#include <sstream>

namespace {
using namespace factor_audit;
using Byte=uint8_t;
using Header=array<W,8>;
using Line=array<W,6>;
constexpr W plain=0x32465344,fold=0x314c4644,scale=W(1)<<56;
constexpr W tag=W(1)<<60,none=~W(0),payload=tag-1;

void readExact(istream& f,void* p,size_t n){
    need(bool(f.read(static_cast<char*>(p),n)),"short input");
}
void put(ostream& f,const void* p,size_t n){
    need(bool(f.write(static_cast<const char*>(p),n)),"short output");
}
Header readHeader(istream& f,W kind){
    Header h{};
    readExact(f,h.data(),sizeof h);
    need(h[0]==kind&&1<=h[1]&&h[1]<=4&&h[2]<=1&&h[4]==scale&&
        h[5]==(h[2]?1:3)*scale+1,"input header");
    return h;
}
struct Output {
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    string file;
    ofstream out;
    explicit Output(string f):file(move(f)){
        need(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"digest init");
        if(file.size()){out.open(file+".part",ios::binary);need(bool(out),"output file");}
    }
    ~Output(){EVP_MD_CTX_free(ctx);}
    void append(const void* p,size_t n){
        if(file.size())put(out,p,n);
        need(EVP_DigestUpdate(ctx,p,n)==1,"digest update");
    }
    void finish(const string& name){
        unsigned char b[32];unsigned size=0;
        need(EVP_DigestFinal_ex(ctx,b,&size)==1&&size==32,"digest");
        ostringstream s;
        s<<hex<<setfill('0');
        for(auto a:b)s<<setw(2)<<int(a);
        if(file.size()){
            out.close();need(bool(out)&&!rename((file+".part").c_str(),file.c_str()),"commit grid");
        }
        cout<<s.str()<<"  "<<(file.empty()?name:file)<<endl;
    }
};
struct Grid:Catalog{
    Header header;
    W bias,live;
    vector<U> made;
    vector<array<U,6>> target;
    W anchors=0,bar=0,count=0,peak=0;
    vector<int> row;
    explicit Grid(Header h):Catalog(h[1]),header(h),bias(h[5]),live(h[7]),
        made(m),target(m),row(m){
        need(W(m)==h[6]&&live==array<W,5>{0,601,106552,7953353,339136154}[n],"size");
        for(int x=1;x<m;x++){
            for(int i=0;i<moves[x].count;i++){
                auto a=moves[x].steps[i];target[x][a.die]|=1u<<a.touch;
            }
            for(int j=1;j<25;j++)if(man[x].count[j]>=2)made[x]|=1u<<j;
        }
    }
    bool seed(int x,int y)const{
        if(x>=marked)return true;
        if(y>=marked||!made[x])return false;
        for(auto a:target[y])if(!(a&~made[x]))return true;
        return false;
    }
    bool legal(int a,int b)const{return !(man[a].conflict&man[b].occupied);}
    int positions(int x){
        int size=0;
        for(int y=1;y<m;y++)if(legal(x,y))row[size++]=y;
        count+=size;
        return size;
    }
    void summary()const{
        need(count==live,"position count");
        cerr<<"boards="<<count<<" bar="<<bar<<" reversedPass="<<anchors-bar
            <<" anchors="<<anchors<<" peakWidth="<<peak
            <<" unpackedBytes="<<sizeof(Header)+live+8*anchors<<endl;
    }
    void encode(istream& old){
        auto h=readHeader(cin,plain);
        Header want=header;
        need(want[3]!=none,"iteration");
        ++want[3];need(h==want,"adjacent iterations");
        h[0]=fold;put(cout,h.data(),sizeof h);
        vector<W> first(m),second(m),save(m);
        vector<Byte> gap(m);
        for(int x=1;x<m;x++){
            int length=positions(x),k=0;
            readExact(old,first.data(),length*sizeof(W));
            readExact(cin,second.data(),length*sizeof(W));
            for(int j=0;j<length;j++){
                W u=first[j],v=second[j];
                need(u&&v&&u<2*bias&&v<2*bias,"price range");
                W width=(h[3]&1)?v-u:u-v;
                need(width<=255,"width or orientation");
                gap[j]=Byte(width);peak=max(peak,width);
                if(seed(x,row[j]))save[k++]=u;
            }
            put(cout,gap.data(),length);
            put(cout,save.data(),k*sizeof(W));
            anchors+=k;if(x>=marked)bar+=k;
        }
        need(old.peek()==EOF&&old.eof()&&cin.peek()==EOF&&cin.eof(),"extra data");
        cout.flush();need(bool(cout),"flush");
        summary();
    }
};

struct Restore:Grid{
    unique_ptr<W[]> table;
    unique_ptr<Byte[]> gap;
    unique_ptr<W[]> storage;
    vector<array<W*,6>> cache;
    vector<array<int,6>> index;
    vector<vector<int>> layer;
    vector<int> pip;
    array<int,6> sizes{};
    W bytes=0;
    explicit Restore(Header h):Grid(h),cache(m),index(marked),layer(n*24+1),pip(marked){
        need(h[3]>0,"last iteration");
        int p=n*24;
        for(int x=1;x<marked;x++){
            for(int j=1;j<25;j++)pip[x]+=j*man[x].count[j];
            layer[pip[x]].push_back(x);
        }
        // Non-hit suffixes of a doublet are read only after two
        // successful moves. They are between 1 and 2*d pips behind.
        for(int d=0;d<6;d++){
            int window=0;
            for(int j=1;j<=p;j++){
                window+=int(layer[j].size());
                int a=j-2*(d+1)-1;
                if(a>0)window-=int(layer[a].size());
                sizes[d]=max(sizes[d],window);
            }
            int id=0;
            for(auto& group:layer)for(auto x:group)index[x][d]=(id++)%sizes[d];
            bytes+=W(marked)*sizes[d]*sizeof(W);
        }
        bytes+=W(m-marked)*marked*6*sizeof(W);
        cerr<<"working="<<bytes+W(m)*m*9<<" suffix="<<bytes<<" maxPips="<<p
            <<" threads="<<omp_get_max_threads()<<endl;
        table.reset(new W[W(m)*m]);gap.reset(new Byte[W(m)*m]);
        storage.reset(new W[bytes/sizeof(W)]);
        auto ptr=storage.get();
        for(int y=0;y<m;y++)for(int d=0;d<6;d++){
            cache[y][d]=ptr;
            ptr+=(y<marked?sizes[d]:marked);
        }
        need(ptr==storage.get()+bytes/sizeof(W),"cache layout");
    }
    void load(){
        vector<W> saved(m);
        vector<int> slot(m);
        vector<Byte> w(m);
        for(int x=1;x<m;x++){
            int length=positions(x),k=0;
            for(int j=0;j<length;j++)slot[j]=seed(x,row[j])?k++:-1;
            readExact(cin,w.data(),length);
            readExact(cin,saved.data(),k*sizeof(W));
            for(int j=0;j<length;j++){
                U id=U(x)*m+row[j];
                gap[id]=w[j];peak=max(peak,W(w[j]));
                W a=slot[j]<0?0:saved[slot[j]];
                need((a||slot[j]<0)&&a<2*bias,"seed range");
                table[id]=a;
            }
            anchors+=k;if(x>=marked)bar+=k;
        }
        need(cin.peek()==EOF&&cin.eof(),"trailing bytes");
        summary();
    }
    W end(int y)const{
        return bias-(header[2]||man[y].count[0]?1:man[y].rear>=19?3:2)*scale;
    }
    inline W child(int x,int y)const{
        if(!x)return end(y);
        W a=table[U(y)*m+x];
        need(a!=0,"missing child");
        return a;
    }
    inline W &suffix(int x,int y,int d){
        return cache[y][d][y>=marked?x:index[x][d]];
    }
    // The first and second step are enumerated directly. A partial
    // doublet continuation is tagged with 0, 1 or 2 unused moves.
    W evaluate(int x,int y){
        W first[6],two[6],four[6],both[15];
        fill_n(first,6,none);fill_n(two,6,none);fill_n(four,6,none);fill_n(both,15,none);
        W prefixes=0;
        auto &l=moves[x];
        for(int i=0;i<l.count;i++){
            auto a=l.steps[i];
            int b=landing[y][a.touch];if(b<0)continue;
            int t=a.child,d=a.die;
            first[d]=min(first[d],child(t,b));
            auto &k=moves[t];
            for(int j=0;j<k.count;j++){
                auto c=k.steps[j];
                int z=landing[b][c.touch];if(z<0)continue;
                ++prefixes;
                W v=child(c.child,z);
                if(c.die==d){
                    two[d]=min(two[d],v);
                    W w=c.child?suffix(c.child,z,d):2*tag+v;
                    four[d]=min(four[d],w);
                }else{
                    auto& a2=both[key[d][c.die]];
                    a2=min(a2,v);
                }
            }
        }
        W sum=0;
        for(int d=0;d<6;d++){
            for(int e=0;e<d;e++){
                W v=both[key[d][e]];
                if(v==none)v=first[d];
                if(v==none)v=first[e];
                if(v==none)v=child(x,y);
                sum+=v;
            }
        }
        sum*=2;
        for(int d=0;d<6;d++){
            W v=two[d];
            if(v==none)v=first[d]==none?2*tag+child(x,y):tag+first[d];
            suffix(x,y,d)=v;
            sum+=(four[d]==none?v:four[d])&payload;
        }
        W now=(72*bias-sum+(header[3]%2?35:0))/36;
        U i=U(x)*m+y;
        W prior=header[3]%2?now-gap[i]:now+gap[i];
        need(now>0&&now<2*bias&&prior>0&&prior<2*bias,"decoded range");
        if(table[i])need(table[i]==prior,"reversed-pass check");
        else table[i]=prior;
        return prefixes;
    }
    void decode(){
        int p=n*24;
        W total=0;
        atomic_bool bad=false;
        // The other player is on the bar. Every child is a seed.
        // Hitting increases the bar count at intermediate steps.
        for(int j=n;j>=1;j--){
            auto& side=bars[j];
            #pragma omp parallel for schedule(dynamic,4) reduction(+:total)
            for(int i=0;i<int(side.size());i++){
                int y=side[i];
                try {
                    for(int x=1;x<marked;x++)if(legal(x,y))total+=evaluate(x,y);
                }catch(const exception&){bad.store(true);}
            }
            need(!bad.load(),"bar reconstruction");
        }
        cerr<<"bar suffixes ready"<<endl;
        auto start=Clock::now();
        #pragma omp parallel reduction(+:total)
        for(int s=2;s<=2*p;s++){
            #pragma omp for schedule(dynamic,16)
            for(int y=1;y<marked;y++){
                int j=s-pip[y];
                if(j<=0||j>p||bad.load())continue;
                try {
                    for(int x:layer[j])if(legal(x,y))total+=evaluate(x,y);
                }catch(const exception&){bad.store(true);}
            }
            #pragma omp single
            if(s%24==0)cerr<<"pips="<<s<<" seconds="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
        need(!bad.load(),"missing dependency, range or reversed-pass mismatch");
        cerr<<"regenerated="<<live-bar<<" prefixes="<<total<<endl;
    }
    void save(const string& name){
        Output first(name=="-"?"":name+".prev"),second(name=="-"?"":name+".last");
        Header h=header;h[0]=plain;
        second.append(h.data(),sizeof h);--h[3];
        first.append(h.data(),sizeof h);
        vector<W> a(m),b(m);
        for(int x=1;x<m;x++){
            int j=0;
            for(int y=1;y<m;y++)if(legal(x,y)){
                U id=U(x)*m+y;
                W u=table[id],v=header[3]%2?u+gap[id]:u-gap[id];
                need(u&&u<2*bias&&v&&v<2*bias,"emitted range");
                a[j]=u;b[j]=v;++j;
            }
            first.append(a.data(),j*sizeof(W));second.append(b.data(),j*sizeof(W));
        }
        first.finish("prev");second.finish("last");
    }
};
}
int main(int argc,char** argv)try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    need(argc==3,"factor_fold pack FILE.prev < FILE.last | unpack BASE_OR_DASH < FILE.fold");
    string cmd=argv[1];
    if(cmd=="pack"){
        ifstream f(argv[2],ios::binary);
        Grid g(readHeader(f,plain));g.encode(f);
    }else{
        need(cmd=="unpack","operation");
        Restore g(readHeader(cin,fold));g.load();g.decode();g.save(argv[2]);
    }
}catch(const exception& e){cerr<<"factor_fold: "<<e.what()<<'\n';return 1;}
