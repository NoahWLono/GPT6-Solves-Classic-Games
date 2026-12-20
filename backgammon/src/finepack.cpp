// Compact reversible differences against a checked 2^28 certificate.
// One 40-bit offset and one 8-bit width for each field. Split by byte
// planes, XORing the two centered records. Input and output are little endian.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Coarse=array<int32_t,8>;
using Precise=array<int64_t,8>;
constexpr int64_t scale=int64_t(1)<<28;
constexpr int block=1<<19;
void check(bool b){if(!b)throw runtime_error("bad input, range or output");}
int main(int argc,char**argv)try{
    static_assert(endian::native==endian::little && sizeof(Coarse)==32 && sizeof(Precise)==64);
    bool encode=argc==5&&string(argv[1])=="pack";
    if(!encode && !(argc==4&&string(argv[1])=="unpack"))
        throw invalid_argument("finepack pack N base.raw fine.raw | unpack N base.raw");
    int n=stoi(argv[2]);check(1<=n&&n<=3);
    int m=n==1?26:n==2?351:3276;
    ifstream base(argv[3],ios::binary),fine;
    if(encode)fine.open(argv[4],ios::binary);
    vector<Coarse> c(block);
    vector<Precise> x(block);
    vector<uint8_t> planes(24*block);
    for(int j=0;j<m*m;j+=block){
        int k=min(block,m*m-j);
        check(bool(base.read((char*)c.data(),k*sizeof(Coarse))));
        if(encode)check(bool(fine.read((char*)x.data(),k*sizeof(Precise))));
        else check(fread(planes.data(),1,k*24,stdin)==size_t(k*24));
        for(int i=0;i<k;i++){
            uint64_t ordinary=0;
            for(int r=0;r<4;++r){
                int col=2*r;
                int64_t a=c[i][col]*scale,b=c[i][col+1]*scale;
                check(a<=b && a>= -3*scale*scale && b<=3*scale*scale);
                auto &l=x[i][col];auto &u=x[i][col+1];
                if(encode){
                    check(a<=l&&l<=u&&u<=b&&u-l<256&&l-a<(1LL<<40));
                    uint64_t z=(uint64_t(u-l)<<40)|uint64_t(l-a);
                    if(r==2)ordinary=z;
                    if(r==3)z^=ordinary;
                    for(int t=0;t<6;++t)planes[(6*r+t)*k+i]=uint8_t(z>>(8*t));
                }else{
                    uint64_t z=0;
                    for(int t=5;t>=0;--t)z=(z<<8)|planes[(6*r+t)*k+i];
                    if(r==2)ordinary=z;
                    if(r==3)z^=ordinary;
                    l=a+int64_t(z&((1LL<<40)-1));u=l+int64_t(z>>40);
                    check(u<=b);
                }
            }
        }
        if(encode)check(fwrite(planes.data(),1,k*24,stdout)==size_t(k*24));
        else check(fwrite(x.data(),sizeof(Precise),k,stdout)==size_t(k));
    }
    check(base.peek()==EOF && (encode?fine.peek()==EOF:getchar()==EOF));
    check(fflush(stdout)==0);
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
