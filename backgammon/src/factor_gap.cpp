// Lossless companion grid for a pair of converged DSF2 iterates.
// Encode or restore the second grid on a pipe. A whole-file digest is
// still needed to bind the gap stream to the right first grid.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Word=uint64_t;
using Header=array<Word,8>;
static_assert(endian::native==endian::little);
static void require(bool ok,const char* reason){if(!ok)throw runtime_error(reason);}
static void read_exact(istream& f,void* buf,size_t bytes){
    require(bool(f.read(static_cast<char*>(buf),bytes)),"truncated input");
}
static void output(const void* buf,size_t bytes){
    require(bool(cout.write(static_cast<const char*>(buf),bytes)),"write failed");
}
int main(int argc,char** argv)try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    require(argc==3,"usage: factor_gap pack|unpack FILE.prev < input > output");
    const bool pack=string(argv[1])=="pack";
    require(pack||string(argv[1])=="unpack","unknown mode");
    ifstream first(argv[2],ios::binary);
    Header a,b;
    read_exact(first,a.data(),sizeof a);
    auto [magic,n,late,iteration,scale,bias,sides,live]=a;
    require(magic==0x32465344 && n>=1 && n<=4 && late<=1 && scale==(Word(1)<<56) &&
            bias==(late?1:3)*scale+1 && sides>=26 && sides<=23751 &&
            iteration<numeric_limits<Word>::max() && live && live<sides*sides,"first header");
    read_exact(cin,b.data(),sizeof b);
    ++a[3];
    if(!pack)a[0]=0x31475344;
    require(b==a,"mismatched pair");
    b[0]=pack?0x31475344:0x32465344;
    output(b.data(),sizeof b);
    constexpr size_t block=65536;
    vector<Word> u(block),v(block);
    vector<uint8_t> gap(block);
    array<Word,256> histogram{};
    for(Word done=0;done<live;){
        const size_t k=min<Word>(block,live-done);
        read_exact(first,u.data(),8*k);
        if(pack)read_exact(cin,v.data(),8*k);
        else read_exact(cin,gap.data(),k);
        for(size_t i=0;i<k;i++){
            require(u[i]>0&&u[i]<2*bias,"first value");
            if(pack){
                Word width=iteration%2?u[i]-v[i]:v[i]-u[i];
                require(width<=255,"reversed endpoints or width exceeds one byte");
                gap[i]=uint8_t(width);
            }else v[i]=iteration%2?u[i]-gap[i]:u[i]+gap[i];
            require(v[i]>0&&v[i]<2*bias,"second value");
            histogram[gap[i]]++;
        }
        if(pack)output(gap.data(),k);
        else output(v.data(),8*k);
        done+=k;
    }
    require(first.peek()==EOF&&first.eof()&&cin.peek()==EOF&&cin.eof(),"trailing input");
    cout.flush();
    require(bool(cout),"flush failed");
    cerr<<"rows="<<live<<" iteration="<<iteration+1<<" width counts";
    for(size_t j=0;j<histogram.size();j++)if(histogram[j])cerr<<" "<<j<<"="<<histogram[j];
    cerr<<'\n';
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
