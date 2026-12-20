// Transcode the old little-endian integer tables directly to the new
// stage digests in row order. No Bellman logic or new graph code.
#include <array>
#include <iostream>
#include <memory>
#include <cstdint>
#include <stdexcept>
#include <fstream>
#include <vector>
#include <bit>
#include <openssl/evp.h>
#include <iomanip>
using namespace std;
using W=uint64_t;
using Wide=__uint128_t;
using Wire=array<array<uint16_t,4>,18>;
using Hash=array<unsigned char,32>;
void need(bool x,const char* s){if(!x)throw runtime_error(s);}
struct Digest{
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    Digest(){need(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"init");}
    void add(const void* data,size_t n){need(EVP_DigestUpdate(ctx,data,n)==1,"update");}
    Hash get(){
        Hash h;unsigned n;
        need(EVP_DigestFinal_ex(ctx,h.data(),&n)==1&&n==32,"digest");return h;
    }
    ~Digest(){EVP_MD_CTX_free(ctx);}
};
int main(int argc,char**argv)try{
    if(argc!=3)throw invalid_argument("compare_sweep n digests < prior.raw");
    static_assert(endian::native==endian::little&&sizeof(Wire)==144);
    int n=stoi(argv[1]);
    need(n==3||n==4,"size");
    auto size=[&](int d){int m=1;for(int p=1;p<=n;p++)m=m*(d+p)/p;return m-1;};
    vector<Digest> stages(size(12)+1);
    Digest prior;
    W pairs=0;
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int digits=(12*n+1+2)/3;
    for(int far=1;far<=23;far++)for(int i=size(far-1)+1;i<=size(far);i++){
        for(int j=1;j<=size(24-far);j++){
            array<W,16> data{};
            size_t bytes=n*32;
            need(bool(cin.read((char*)data.data(),bytes)),"short old table");
            prior.add(data.data(),bytes);
            Wire out{};
            for(int f=0;f<4;f++){
                W v[5]{},carry=0;
                for(int k=0;k<n;k++){
                    Wide r=Wide(data[n*f+k])*1296+carry;
                    v[k]=W(r);carry=r>>64;
                }
                v[n]=carry;
                for(int d=digits-1;d>=0;d--){
                    W t=0;
                    for(int k=n;k>=0;k--){
                        Wide r=(Wide(t)<<64)+v[k];
                        v[k]=r/46656;t=r%46656;
                    }
                    out[d][f]=t;
                }
                need(v[0]<=1,"old price");
                if(v[0])for(auto& a:out)need(a[f]==0,"old price above one");
                out[0][f]+=uint16_t(v[0]*46656);
            }
            // Pairs (i,j) with j<i finish the column half of stage j.
            // For j>=i the row half of stage i is being constructed.
            stages[min(i,j)].add(&out,sizeof(out));
            pairs++;
        }
    }
    need(cin.peek()==EOF,"trailing old data");
    cout<<"raw=";
    for(auto x:prior.get())cout<<hex<<setw(2)<<setfill('0')<<int(x);
    cout<<dec<<endl;
    ifstream proof(argv[2],ios::binary);
    for(int k=1;k<=size(12);k++){
        Hash q;
        need(bool(proof.read((char*)q.data(),q.size())),"short proof");
        if(stages[k].get()!=q){cerr<<"stage="<<k<<endl;throw runtime_error("value mismatch");}
    }
    need(proof.peek()==EOF,"extra proof data");
    cout<<"remaining="<<n<<" pairs="<<pairs<<" fields="<<4*pairs<<" agree"<<endl;
}catch(const exception& e){cerr<<e.what()<<endl;return 1;}
