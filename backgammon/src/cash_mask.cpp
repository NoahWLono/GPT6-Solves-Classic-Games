// Make an untrusted list of possible prices to retain. A set bit requests
// full precision. An unset bit is safe only if subsequent checks succeed.
#include "codec.hpp"
using U=uint64_t;
int main(int argc,char **argv){
    if(argc!=5)throw invalid_argument("cash_mask owned.dsc center.dsc jacoby.delta.dsc result");
    Source owner(argv[1]),center(argv[2]),delta(argv[3]);
    center.compatible(delta);
    int n=center.h.n;
    check(n==54264&&owner.h.n==center.h.n&&owner.h.word==2&&owner.h.fields==2&&
        center.h.fields==1&&center.h.word==2,"dimension");
    vector<uint16_t> o(n*H*2),v(n*H),d(n*H);
    U pairs=U(n-1)*(n-1),ones=0;
    vector<unsigned char> mask((pairs+7)/8,0);
    for(int j=0;j<n;j+=H){
        owner.readRows(j,o);center.readRows(j,v);delta.readRows(j,d);
        int m=min(H,n-j);
        for(int k=0;k<m*n;k++){
            int a=k%n,b=j+k/n;
            if(!a||!b)continue;
            int x=int16_t(o[k*2]),y=min(int(int16_t(v[k])),int(int16_t(d[k]+v[k])));
            // Rounding an omitted offer up to 1/64 adds < 256 grid points.
            if(2*(x-40)>=16383||2*x+256<=y-40)continue;
            int i=min(a,b);
            U t=pairs-U(n-i)*(n-i)+(a==i?b-i:n-i+a-i-1);
            check(t<pairs,"index");
            mask[t>>3]|=1<<(t&7);ones++;
        }
    }
    ofstream out(argv[4],ios::binary);
    const size_t piece=1<<20;
    vector<unsigned char> buf(ZSTD_compressBound(piece));
    for(size_t i=0;i<mask.size();i+=piece){
        size_t z=ZSTD_compress(buf.data(),buf.size(),mask.data()+i,min(piece,mask.size()-i),5);
        check(!ZSTD_isError(z),"compress");
        uint32_t sz=z;out.write((const char*)&sz,4);out.write((const char*)buf.data(),sz);
    }
    out.close();check(bool(out),"write");
    cout<<"pairs="<<pairs<<" full-request="<<ones<<" bytes="<<filesystem::file_size(argv[4])<<endl;
}
