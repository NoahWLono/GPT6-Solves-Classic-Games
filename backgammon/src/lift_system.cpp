// Exact policy evaluation by Schur elimination and base-p lifting.
// This generates candidates only. No modular computations are trusted by
// the verifier. Compilation assumes a little-endian machine.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace {
using Elem=uint16_t;
constexpr int P=32749,inv36=20923,R=3;
constexpr bool prime(){for(int d=2;d*d<=P;d++)if(!(P%d))return false;return true;}
static_assert(prime() && 36*inv36%P==1 && 2LL*P*P<INT32_MAX);
static_assert(endian::native==endian::little);
constexpr int N=106552,M=351*351;
constexpr int W[21]={1,2,2,2,2,2,1,2,2,2,2,1,2,2,2,1,2,2,1,2,1};
auto start=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int positive(int x){return (P*80+x)%P;} // residuals in [-72,108], weighted sum in [0,36(P-1)]
int inverse(int x){
    if(x==0)throw logic_error("singular mod p");
    int y=1;
    for(int k=P-2;k;k>>=1,x=x*x%P)if(k&1)y=y*x%P;
    return y;
}
template<typename T>void load(istream&f,T *p,size_t n){
    if(!f.read((char*)p,n*sizeof(T)))throw runtime_error("short input");
}
template<typename T>void save(ostream&f,const T *p,size_t n){
    if(!f.write((const char*)p,n*sizeof(T)))throw runtime_error("write error");
}
uint64_t mix(uint64_t x){ // reproducible projection coefficients
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
using Row=array<int,21>;
struct System {
    vector<int> ids,initial;
    vector<Row> out;
    int q;
    uint64_t fingerprint=1;
    System(string policy,string order,bool singles):ids(N),initial(N),out(N){
        ifstream top(order);
        if(!(top>>q)||q<1||q>8000)throw logic_error("feedback");
        vector<int> inv(M,-1);
        for(int i=0;i<N;i++){
            int a;
            if(!(top>>a)||a<=2||a>=M||inv[a]!=-1)throw logic_error("topology");
            inv[a]=i;ids[i]=a;
            fingerprint=mix(fingerprint+a);
        }
        ifstream f(policy,ios::binary);
        vector<bool> live(N);
        for(int r=0;r<N;r++){
            array<uint32_t,22>a;load(f,a.data(),a.size());
            int i=inv.at(a[0]);if(i<0||live[i])throw logic_error("board");
            live[i]=true;
            for(int k=0;k<21;k++){
                auto b=a[k+1];
                if(b<3)initial[i]+=W[k]*(singles?1:b+1);
                int j=b<3?N:inv.at(b);
                if(j<0||(i>=q&&j!=N&&j>=i))throw logic_error("cycle");
                out[i][k]=j;
                fingerprint=mix(fingerprint+b);
            }
        }
        if(f.peek()!=EOF)throw logic_error("trailing");
        fingerprint=mix(fingerprint+2*q+singles);
        cout<<"variables="<<N<<" core="<<q<<" prime="<<P<<" fingerprint="<<fingerprint<<endl;
    }
    int sum(int i,const Elem *x)const{
        int z=0;
        for(int k=0;k<21;k++)z+=W[k]*x[out[i][k]];
        return z;
    }
};
struct Dense{
    int q,pitch;
    vector<Elem> a,inv;
    vector<int> perm;
    explicit Dense(const System&s):q(s.q),pitch((q+31)/32*32),a(q*pitch),inv(q),perm(q){
        iota(perm.begin(),perm.end(),0);
        constexpr int C=128;
        #pragma omp parallel for schedule(static)
        for(int col=0;col<q;col+=C){
            vector<array<Elem,C>> work(N+1);
            for(int k=0;k<C&&col+k<q;k++)work[col+k][k]=1;
            for(int t=0;t<N;t++){
                int i=(t+q<N?t+q:t+q-N);
                int32_t total[C]={};
                for(int k=0;k<21;k++){
                    const auto& v=work[s.out[i][k]];
                    #pragma omp simd
                    for(int j=0;j<C;j++)total[j]+=W[k]*v[j];
                }
                if(i>=q){
                    #pragma omp simd
                    for(int j=0;j<C;j++)work[i][j]=(P-total[j]%P)*inv36%P;
                }else{
                    for(int j=0;j<C&&col+j<q;j++)a[i*pitch+col+j]=(total[j]+36*(i==col+j))%P;
                }
            }
        }
        cout<<"Schur seconds="<<elapsed()<<endl;
        int swapped=0;
        for(int k=0;k<q;k++){
            int r=k;
            for(;r<q&&!a[r*pitch+k];r++);
            if(r==q)throw logic_error("zero pivot modulo prime");
            auto v=&a[k*pitch];
            if(k!=r){
                swap_ranges(v,v+pitch,&a[r*pitch]);
                swap(perm[k],perm[r]);swapped++;
            }
            int d=inverse(v[k]);inv[k]=d;
            #pragma omp parallel for schedule(static) if(q-k>512)
            for(int i=k+1;i<q;i++){
                Elem* u=&a[i*pitch];
                int m=u[k]*d%P;
                if(!m)continue;
                u[k]=m;
                #pragma omp simd
                for(int j=k+1;j<q;j++)u[j]=(P*P+u[j]-m*v[j])%P;
            }
        }
        cout<<"LU seconds="<<elapsed()<<" pivotsSwapped="<<swapped<<endl;
    }
    static int dot(const Elem* a,const Elem* b,int lo,int hi){
        uint64_t v=0;
        #pragma omp simd reduction(+:v)
        for(int j=lo;j<hi;j++)v+=a[j]*b[j];
        return v%P;
    }
    void solve(const Elem* b,Elem* x)const{
        for(int i=0;i<q;i++)x[i]=positive(b[perm[i]]-dot(&a[i*pitch],x,0,i));
        for(int i=q;i--;)x[i]=positive(x[i]-dot(&a[i*pitch],x,i+1,q))*inv[i]%P;
    }
};
struct Digits{
    const System& s;
    int q,at=0;
    vector<int> r;
    array<int64_t,R> carry{};
    vector<array<uint8_t,R>> projections;
    vector<Elem> b,x;
    string path;
    fstream file;
    Digits(const System&sys,const string&prefix,bool resume)
        :s(sys),q(s.q),r(s.initial),projections(N),b(q),x(N+R+1),path(prefix){
        for(int i=0;i<N;i++)for(int j=0;j<R;j++)
            projections[i][j]=(mix(3ULL*s.ids[i]+j)>>56)&127;
        uint32_t h[4]={P,N,uint32_t(q),R};
        string target=path+".dgs";
        if(!resume){
            file.open(target,ios::binary|ios::out|ios::trunc);
            save(file,h,4);save(file,s.ids.data(),q);
        }else{
            ifstream cp(path+".ckpt",ios::binary);
            uint64_t fp;load(cp,&fp,1);load(cp,&at,1);
            if(fp!=s.fingerprint||at<0||at>100000)throw logic_error("checkpoint");
            load(cp,carry.data(),R);load(cp,r.data(),N);
            auto bytes=16LL+4*q+2LL*(q+R)*at;
            if(filesystem::file_size(target)<uint64_t(bytes))throw logic_error("truncated");
            filesystem::resize_file(target,bytes);
            file.open(target,ios::binary|ios::out|ios::app);
            cout<<"resuming="<<at<<endl;
        }
        if(!file)throw runtime_error("opening digit stream");
    }
    void step(const Dense&lu){
        fill_n(x.begin(),q,0);
        x[N]=0;
        for(int i=q;i<N;i++)x[i]=positive(r[i]-s.sum(i,x.data()))*inv36%P;
        for(int i=0;i<q;i++)b[i]=positive(r[i]-s.sum(i,x.data()));
        lu.solve(b.data(),x.data());
        for(int t=0;t<N;t++){
            int i=(t+q<N?t+q:t+q-N);
            int e=r[i]-s.sum(i,x.data());
            if(i>=q)x[i]=positive(e)*inv36%P;
            int delta=e-36*x[i];
            if(delta%P)throw logic_error("residual");
            r[i]=delta/P;
        }
        save(file,x.data(),q);
        auto total=carry;
        for(int i=0;i<N;i++)for(int j=0;j<R;j++)total[j]+=projections[i][j]*x[i];
        for(int j=0;j<R;j++){
            carry[j]=total[j]/P;
            Elem v=total[j]%P;save(file,&v,1);
        }
        at++;
    }
    void checkpoint(){
        file.flush();if(!file)throw runtime_error("stream");
        string tmp=path+".tmp";
        ofstream cp(tmp,ios::binary);
        save(cp,&s.fingerprint,1);save(cp,&at,1);
        save(cp,carry.data(),R);save(cp,r.data(),N);
        cp.close();if(!cp)throw runtime_error("checkpoint write");
        filesystem::rename(tmp,path+".ckpt");
        cout<<"digits="<<at<<" seconds="<<elapsed()<<endl;
    }
};
}
int main(int argc,char**argv)try{
    if(argc<5||argc>7)throw invalid_argument("lift_system policy.bin order.txt prefix digits [resume] [single]");
    bool resume=false,single=false;
    for(int i=5;i<argc;i++){
        if(string(argv[i])=="resume")resume=true;
        else if(string(argv[i])=="single")single=true;
        else throw invalid_argument("option");
    }
    int limit=stoi(argv[4]);if(limit<1||limit>100000)throw invalid_argument("digits");
    System s(argv[1],argv[2],single);
    Digits d(s,argv[3],resume);
    if(d.at==limit)return 0;
    if(d.at>limit)throw logic_error("limit below checkpoint");
    Dense lu(s);
    while(d.at<limit){
        d.step(lu);
        if(d.at%512==0||d.at==limit)d.checkpoint();
    }
}catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
