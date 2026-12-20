// Count nonintegral boundary prices that could affect either center.
// This is a budget calculation. No conclusions rely on this prefilter.
#include "codec.hpp"
#include "bear.hpp"
#include <iomanip>
#include <openssl/evp.h>
using U=uint64_t;
struct Digest{
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    Digest(){check(ctx&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"sha");}
    void add(const void*x,size_t n){check(EVP_DigestUpdate(ctx,x,n)==1,"add");}
    void close(){
        unsigned char h[32];unsigned n=0;
        check(EVP_DigestFinal_ex(ctx,h,&n)==1&&n==32,"digest");
        for(int i=0;i<32;i++)cout<<hex<<setw(2)<<setfill('0')<<int(h[i]);
        cout<<dec<<endl;EVP_MD_CTX_free(ctx);
    }
};
int main(int argc,char **argv){
    if(argc!=4)throw invalid_argument("cash_count owned.dsc center.dsc jacoby.delta.dsc");
    Source owner(argv[1]),center(argv[2]),delta(argv[3]);
    center.compatible(delta);
    int n=center.h.n;
    check(n==54264&&owner.h.n==center.h.n&&owner.h.word==2&&owner.h.fields==2&&
        center.h.fields==1&&center.h.word==2,"dimension");
    Digest a,b,c;
    bg::Graph g(15);
    vector<uint16_t> o(n*H*2),v(n*H),d(n*H);
    U high=0,low=0,near=0,take=0,cash=0,raw=0;
    vector<U> read(n);
    for(int j=0;j<n;j+=H){
        owner.readRows(j,o);center.readRows(j,v);delta.readRows(j,d);
        int m=min(H,n-j);
        for(int k=0;k<m*n;k++){
            d[k]=uint16_t(v[k]+d[k]);
            int i=k%n,other=j+k/n;
            if(!i||!other)continue;
            int x=int16_t(o[k*2]),y=min(int(int16_t(v[k])),int(int16_t(d[k])));
            if(2*(x-40)>=16383){high++;continue;}
            if(2*x<y-40){low++;continue;}
            near++;
            if(2*x>=16383)cash++;
            else if(2*x>=y)take++;
            int w=min(g.depth[i]*2-1,g.depth[other]*2)/3+1;
            raw+=2*w+1;read[min(i,other)]+=2*w+1;
        }
        a.add(o.data(),m*n*4);b.add(v.data(),m*n*2);c.add(d.data(),m*n*2);
        if(j%8192==0)cout<<"at="<<j<<" high="<<high<<" low="<<low<<" near="<<near<<" raw="<<raw<<endl;
    }
    a.close();b.close();c.close();
    cout<<"high="<<high<<" low="<<low<<" near="<<near<<" among-near-cash="<<cash
        <<" among-near-take="<<take<<" raw="<<raw<<endl;
    U total=0;
    for(int i=1;i<n;i++){
        total+=read[i];
        if(i%4096==0||i==n-1)cout<<"stage="<<i<<" journal<="<<total<<endl;
    }
}
