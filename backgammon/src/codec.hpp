#pragma once
// Lossless, seekable codec for little-endian square signed integer matrices.
// Each independent tile takes mixed finite differences modulo 2^(8*word).
// Zigzag, transpose byte planes and zstd. Fall back to uncompressed planes.
#include <zstd.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#include <filesystem>

using namespace std;
using Byte=unsigned char;
using Buf=vector<Byte>;
constexpr int H=64,W=2048;
constexpr uint32_t magic=0x31435344; // DSC1
static_assert(endian::native==endian::little);
void check(bool b,const char *s){if(!b)throw runtime_error(s);}
struct Format {
    uint32_t id=magic,n=0,word=0,fields=0;
    void validate() const {
        check(id==magic && n>0 && n<=65535 && (word==4||word==2) && (fields==1||fields==2),"header");
    }
    size_t rows() const {return (n+H-1)/H;}
    size_t cols() const {return (n+W-1)/W;}
    size_t raw() const {return size_t(n)*n*word*fields;}
    size_t header() const {return 16+8*(rows()*cols()+1);}
};
static_assert(sizeof(Format)==16);

template<class T> Buf encode(const T *base,int m,int k,int pitch,int fields) {
    const size_t size=size_t(m)*k;
    const size_t bytes=size*fields*sizeof(T);
    const int shift=sizeof(T)*8-1;
    Buf a(bytes);
    for(int r=0;r<fields;++r) {
        vector<T> prev(k);
        for(int y=0;y<m;++y) {
            T left=0;
            auto p=base+size_t(y)*pitch*fields;
            for(int x=0;x<k;++x) {
                T value=p[x*fields+r];
                T diff=T(value-prev[x]);
                T mixed=T(diff-left);
                left=diff;prev[x]=value;
                T zz=T(T(mixed<<1)^T(0-(mixed>>shift)));
                for(size_t b=0;b<sizeof(T);++b)
                    a[(r*sizeof(T)+b)*size+y*k+x]=Byte(zz>>(8*b));
            }
        }
    }
    Buf out(ZSTD_compressBound(bytes));
    size_t z=ZSTD_compress(out.data(),out.size(),a.data(),bytes,2);
    check(!ZSTD_isError(z),"compress");
    if(z>=bytes) return a;
    out.resize(z);
    return out;
}
template<class T> void decode(const Buf &input,T *base,int m,int k,int pitch,int fields) {
    const size_t size=size_t(m)*k;
    const size_t bytes=size*fields*sizeof(T);
    Buf a(bytes);
    if(input.size()==bytes)a=input;
    else check(ZSTD_decompress(a.data(),bytes,input.data(),input.size())==bytes,"decompress");
    for(int r=0;r<fields;++r) {
        vector<T> prev(k);
        for(int y=0;y<m;++y) {
            T left=0;
            auto p=base+size_t(y)*pitch*fields;
            for(int x=0;x<k;++x) {
                T zz=0;
                for(size_t b=0;b<sizeof(T);++b)
                    zz|=T(a[(r*sizeof(T)+b)*size+y*k+x])<<(8*b);
                T mixed=T((zz>>1)^T(0-(zz&1)));
                left=T(left+mixed);
                p[x*fields+r]=prev[x]=T(left+prev[x]);
            }
        }
    }
}

struct Source {
    ifstream f;
    Format h;
    vector<uint64_t> off;
    explicit Source(const char *file): f(file,ios::binary) {
        check(bool(f.read((char*)&h,16)),"format");
        h.validate();
        off.resize(h.rows()*h.cols()+1);
        check(bool(f.read((char*)off.data(),off.size()*8)),"index");
        check(off[0]==h.header() && off.back()==filesystem::file_size(file),"file size");
        for(size_t k=0;k+1<off.size();k++)
            check(off[k]<off[k+1] && off[k+1]-off[k]<=H*W*h.fields*h.word,"offset");
    }
    Buf tile(int j,int i) {
        size_t at=j/H*h.cols()+i/W;
        Buf v(off.at(at+1)-off.at(at));
        f.seekg(off[at]);
        check(bool(f.read((char*)v.data(),v.size())),"tile read");
        return v;
    }
    void compatible(const Source &other) const {
        check(h.n==other.h.n && h.word==other.h.word && h.fields==other.h.fields,"incompatible matrices");
    }
    template<class T> void readRows(int j,vector<T> &slab) {
        int m=min(H,int(h.n)-j);
        vector<Buf> tiles(h.cols());
        for(int i=0;i<int(h.n);i+=W) tiles[i/W]=tile(j,i);
        int bad=0;
        #pragma omp parallel for reduction(+:bad)
        for(int i=0;i<int(h.n);i+=W) {
            try {decode(tiles[i/W],slab.data()+i*h.fields,m,min(W,int(h.n)-i),h.n,h.fields);}
            catch(const exception&){++bad;}
        }
        check(!bad,"damaged tile");
    }
    template<class T> void unpack(Source *reference=nullptr) {
        vector<T> slab(H*h.n*h.fields);
        vector<T> base(reference ? slab.size() : 0);
        if(reference) compatible(*reference);
        for(int j=0;j<int(h.n);j+=H) {
            int m=min(H,int(h.n)-j);
            readRows(j,slab);
            size_t count=size_t(m)*h.n*h.fields;
            if(reference) {
                reference->readRows(j,base);
                for(size_t i=0;i<count;++i) slab[i]=T(slab[i]+base[i]);
            }
            check(fwrite(slab.data(),sizeof(T),count,stdout)==count,"output");
        }
        check(!fflush(stdout),"flush");
    }
    template<class T> void stream(){
        // Fixed-size direct-mapped cache. Cold and evicted tiles decode
        // independently from their absolute offsets.
        array<vector<T>,64> cache;
        array<unsigned,64> tags{};
        unsigned a,b;
        while(cin>>a>>b){
            check(a<h.n && b<h.n,"out of range");
            unsigned j=b/H*H,i=a/W*W;
            unsigned tag=j/H*h.cols()+i/W+1;
            size_t slot=tag%64;
            int m=min(H,int(h.n-j)),k=min(W,int(h.n-i));
            auto &data=cache[slot];
            if(tags[slot]!=tag) {
                data.resize(m*k*h.fields);
                decode(tile(j,i),data.data(),m,k,k,h.fields);
                tags[slot]=tag;
            }
            for(unsigned r=0;r<h.fields;r++)
                cout<<bit_cast<make_signed_t<T>>(data[((b-j)*k+a-i)*h.fields+r])<<(r+1==h.fields?'\n':' ');
            cout.flush();
        }
    }
    template<class T> void get(unsigned a,unsigned b){
        check(a<h.n && b<h.n,"out of range");
        unsigned j=b/H*H,i=a/W*W;
        int m=min(H,int(h.n-j)),k=min(W,int(h.n-i));
        vector<T> data(m*k*h.fields);
        decode(tile(j,i),data.data(),m,k,k,h.fields);
        for(unsigned r=0;r<h.fields;r++)
            cout<<bit_cast<make_signed_t<T>>(data[((b-j)*k+a-i)*h.fields+r])<<(r+1==h.fields?'\n':' ');
    }
};
