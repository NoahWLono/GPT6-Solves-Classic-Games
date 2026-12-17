// Differential test against the published Checkers Arena v1.0.0 data format.
// This is an independent reader for a comparison only, never a proof axiom.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes=std::vector<unsigned char>;
Bytes read(const char* path) {
    std::ifstream file(path,std::ios::binary);
    if(!file) throw std::runtime_error("could not open input");
    return Bytes(std::istreambuf_iterator<char>(file),{});
}
uint32_t word(const Bytes& b, size_t i) {
    return uint32_t(b[i]) | uint32_t(b[i+1])<<8U | uint32_t(b[i+2])<<16U | uint32_t(b[i+3])<<24U;
}
using Counts=std::array<unsigned,4>;
unsigned sig(const Counts& k) {return ((k[0]*5+k[1])*5+k[2])*5+k[3];}
int main(int argc,char** argv) try {
    if(argc!=3) throw std::runtime_error("usage: oracle_compare CHK1-file raw-reference");
    auto ours=read(argv[1]), theirs=read(argv[2]);
    if(ours.size()<8 || ours.size()%8 || word(ours,0)!=0x314b4843 ||
        word(ours,4)>4 || theirs.size()!=7455300)
        throw std::runtime_error("unexpected file format or size");
    std::array<std::array<uint32_t,5>,33> choose{};
    for(unsigned n=0;n<33;++n) {
        choose[n][0]=1;
        if(n) for(unsigned k=1;k<=4;++k) choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
    }
    std::array<int,625> offsets;
    offsets.fill(-1);
    constexpr Counts domains{28,32,28,32};
    unsigned offset=0;
    for(unsigned a=0;a<=4;++a) for(unsigned b=0;a+b<=4;++b)
      for(unsigned c=0;a+b+c<=4;++c) for(unsigned d=0;a+b+c+d<=4;++d) {
        if((!a&&!b) || (!c&&!d)) continue;
        Counts count{a,b,c,d};
        offsets[sig(count)]=offset;
        unsigned size=1;
        for(unsigned i=0;i<4;++i) size*=choose[domains[i]][count[i]];
        offset+=size;
      }
    if(offset!=theirs.size()) throw std::runtime_error("reference signature layout mismatch");
    uint64_t checked=0, skipped=0, distanceMismatch=0;
    std::array<uint64_t,3> labels{};
    for(size_t i=8;i<ours.size();i+=8) {
        auto key=word(ours,i);
        if(key&1U) continue; // red-to-move only, same reference normalization
        auto row=word(ours,i+4);
        Counts counts{}, ranks{};
        for(key >>= 1U; key>1; key>>=7U) {
            unsigned sq=31U-((key>>2U)&31U), c=key&3U;
            unsigned domain=sq-(c==0 ? 4U : 0U);
            if(domain>=domains[c]) throw std::runtime_error("piece outside the reference domain");
            ranks[c]+=choose[domain][++counts[c]];
        }
        int start=offsets[sig(counts)];
        if(start<0) {++skipped; continue;} // synthetic one-side terminal
        unsigned slot=0;
        for(unsigned j=0;j<4;++j) slot=slot*choose[domains[j]][counts[j]]+ranks[j];
        unsigned v=theirs.at(start+slot);
        unsigned ref=v==1 ? 0U : v>=128 ? 2U : 1U;
        if(v==0 || ref!=(row&3U)) {
            std::cerr<<"W/L/D mismatch at key "<<word(ours,i)<<" reference slot "<<start+slot<<": "<<v<<" vs "<<row<<'\n';
            return 2;
        }
        ++labels[ref];
        if(ref && row/4 != (v-(ref==1 ? 2U : 128U))) ++distanceMismatch;
        ++checked;
    }
    std::cout<<"Compared "<<checked<<" reference positions; skipped "<<skipped<<" one-sided synthetic terminals.\n";
    std::cout<<"Draw/win/loss "<<labels[0]<<'/'<<labels[1]<<'/'<<labels[2]<<"; distance mismatches "<<distanceMismatch<<'\n';
    return distanceMismatch ? 3 : 0;
} catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
