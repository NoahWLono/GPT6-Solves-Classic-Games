// Directed rounding on the subgraph that contains every competitive
// checker move throughout an already verified, four-field parent box.
#include "contact_graph.hpp"
namespace {
using I=int64_t;
constexpr I unit=I{1}<<28;
constexpr I S=unit*unit;
using Low=array<int32_t,8>;
struct alignas(64) Row {
    I v[8];
    I &operator[](int i){return v[i];}
    const I &operator[](int i)const{return v[i];}
};
static_assert(sizeof(Row)==64 && endian::native==endian::little);
I floor36(I z) {return (z-(z<0?35:0))/36;}

struct Fast {
    vector<uint32_t> ids,edges;
    void build(const Boards &g,const vector<Low> &db,int a) {
        Generator moves(g);
        vector<uint32_t> legal;
        for(int b=1;b<g.N;b++) if(g.valid(a,b)) {
            int pos=a*g.N+b;
            ids.push_back(pos);
            legal.clear();
            moves.emit(a,b,legal);
            for(auto p=legal.begin();p!=legal.end();) {
                auto end=p+(*p>>24);
                *p&=mask;
                Low best=db[*p];
                for(auto q=p+1;q!=end;q++)for(int j=1;j<8;j+=2)
                    best[j]=min(best[j],db[*q][j]);
                auto size=edges.size();
                for(auto q=p;q!=end;++q) {
                    const auto &x=db[*q];
                    if(x[0]<=best[1]||x[2]<=best[3]||x[4]<=best[5]||x[6]<=best[7])edges.push_back(*q);
                }
                if(size==edges.size())throw logic_error("no candidate");
                edges[size]|=uint32_t(edges.size()-size)<<24;
                p=end;
            }
        }
        edges.shrink_to_fit();
    }
    I sweep(const Row *old,Row *out)const{
        auto p=edges.data();
        I gap=0;
        for(auto s:ids){
            Row sum{};
            for(int weight:weights) {
                auto end=p+(*p>>24);
                Row opt=old[*p++&mask];
                while(p!=end) {
                    const auto &r=old[*p++];
                    #pragma omp simd
                    for(int j=0;j<8;++j) opt.v[j]=min(opt.v[j],r.v[j]);
                }
                #pragma omp simd
                for(int j=0;j<8;++j) sum.v[j]+=weight*opt.v[j];
            }
            Row x;
            for(int i=0;i<8;i+=2) {
                int j=i<4?i^2:i;
                x[i]=floor36(-sum[j+1]);
                x[i+1]=-floor36(sum[j]);
            }
            for(int i=2;i<8;i++)x[i]=max(x[i],min(S,2*x[i&1]));
            for(int i=0;i<8;i+=2) {
                x[i]=max(x[i],old[s][i]);
                x[i+1]=min(x[i+1],old[s][i+1]);
                if(x[i]>x[i+1])throw logic_error("inversion");
                gap=max(gap,x[i+1]-x[i]);
            }
            out[s]=x;
        }
        return gap;
    }
};
template<class T> void read(const string& path,vector<T> &v) {
    ifstream f(path,ios::binary);
    if(!f.read((char*)v.data(),v.size()*sizeof(T))||f.peek()!=EOF)throw runtime_error("input length");
}
void write(const string& path,const vector<Row> &v){
    string temp=path+".tmp";
    ofstream f(temp,ios::binary);
    f.write((char*)v.data(),v.size()*sizeof(Row));
    f.close();
    if(!f||rename(temp.c_str(),path.c_str()))throw runtime_error("write");
}
}
int main(int argc,char** argv) try {
    if(argc<5||argc>6||(argc==6&&string(argv[5])!="resume"))
        throw invalid_argument("refine N coarse.raw fine.raw maxsteps [resume]");
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Boards g(stoi(argv[1]));
    int size=g.N*g.N,steps=stoi(argv[4]);
    if(steps<1)throw invalid_argument("steps");
    vector<Low> db(size);
    read(argv[2],db);
    for(auto &x:db)for(int r=0;r<8;r+=2)if(x[r]<-3*unit||x[r+1]>3*unit||x[r]>x[r+1])
        throw invalid_argument("incompatible parent");
    vector<Fast> graph(g.N);
    I count=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:count)
    for(int a=1;a<g.N;++a){graph[a].build(g,db,a);count+=graph[a].edges.size();}
    vector<Row> x(size);
    if(argc==6)read(argv[3],x);
    for(int i=0;i<size;i++)for(int r=0;r<8;r+=2){
        I l=db[i][r]*unit,h=db[i][r+1]*unit;
        if(argc==5){x[i][r]=l;x[i][r+1]=h;}
        else if(l>x[i][r]||x[i][r+1]>h||x[i][r]>x[i][r+1])throw invalid_argument("incompatible restart");
    }
    db.clear();db.shrink_to_fit();
    auto y=x;
    cout<<"edges="<<count<<" seconds="<<elapsed()<<endl;
    for(int n=1;n<=steps;n++){
        I gap=0;
        #pragma omp parallel for schedule(dynamic,4) reduction(max:gap)
        for(int a=1;a<g.N;a++)gap=max(gap,graph[a].sweep(x.data(),y.data()));
        x.swap(y);
        if(n==1||n%10==0||gap<=128||n==steps)
            cout<<"step="<<n<<" gap="<<gap<<"/"<<S<<" seconds="<<elapsed()<<endl;
        if(n%40==0||gap<=128||n==steps)write(argv[3],x);
        if(gap<=128)break;
    }
} catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
