#pragma once
#include "stripes.hpp"
#include <zstd.h>

namespace stripe {
using Price=array<Word,maxw>;
using Pair=array<Price,2>;
static_assert(sizeof(Pair)==96);
constexpr unsigned char cash=193,literal=194;
inline U before(int i,int n){
    return U(n-1)*(n-1)-U(n-i)*(n-i);
}
struct Mask{
    // All literals if the mask is absent. The mask only affects storage.
    ifstream f;
    Bytes block,buf;
    U pos=0,total=0;
    size_t len=0;
    explicit Mask(string name,int n):total(U(n-1)*(n-1)){
        if(!name.empty()){
            f.open(name,ios::binary);require(bool(f),"mask");
            block.resize(1<<20);buf.resize(ZSTD_compressBound(block.size()));
        }
    }
    bool bit(){
        require(pos<total,"mask index");
        U i=pos++;
        if(!f.is_open())return true;
        if(i%8==0&&(i>>3)%block.size()==0){
            uint32_t z=0;f.read((char*)&z,4);
            require(z<=buf.size()&&bool(f.read((char*)buf.data(),z)),"mask frame");
            len=ZSTD_decompress(block.data(),block.size(),buf.data(),z);
            require(len==min(U(block.size()),(total-i+7)/8),"mask frame size");
        }
        return block[(i>>3)%block.size()]&(1<<(i&7));
    }
    void skip(U t){
        require(t>=pos&&t<=total,"filter order");
        if(f.is_open()){
            while(pos<t){
                if(pos%(8*block.size())==0)bit();
                pos=min(t,(pos/(8*block.size())+1)*(8*block.size()));
            }
        }else pos=t;
    }
    void close(){require(pos==total&&(!f.is_open()||f.peek()==EOF),"mask trailing data");}
};
struct RowHash{
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    RowHash(){require(ctx,"hash context");}
    ~RowHash(){EVP_MD_CTX_free(ctx);}
    void start(){require(EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1,"start hash");}
    void add(const void *p,U n){require(EVP_DigestUpdate(ctx,p,n)==1,"hash update");}
    Hash finish(){
        Hash h{};unsigned s=0;
        require(EVP_DigestFinal_ex(ctx,h.data(),&s)==1&&s==32,"hash finish");
        return h;
    }
};
struct Offer{
    Price d{};
    unsigned char type=0;
};
struct Section{
    Bytes codes,payload,work;
    const int n;
    vector<Offer> left,right;
    explicit Section(int n_):n(n_),left(n_),right(n_){
        work.resize(ZSTD_compressBound(2*n*(2+2*maxw)));
    }
    void clear(){codes.clear();payload.clear();}
    void put(unsigned char code){
        require(code<literal,"literal code required");codes.push_back(code);
    }
    void put(const Price&price){
        codes.push_back(literal);
        int len=trim(price.data(),maxw);payload.push_back(len);
        auto *p=(const unsigned char*)price.data();
        payload.insert(payload.end(),p,p+2*len);
    }
    void seal(int i){
        require(int(codes.size())==2*(n-i)-1,"ticket count");
        codes.insert(codes.end(),payload.begin(),payload.end());
    }
    void write(ofstream& f,int i){
        seal(i);
        size_t z=ZSTD_compress(work.data(),work.size(),codes.data(),codes.size(),1);
        require(!ZSTD_isError(z)&&z<UINT32_MAX,"compress book");
        uint32_t size=z;f.write((const char*)&size,4);f.write((const char*)work.data(),z);
        require(bool(f),"write book");
    }
    // Parse the complete offer book, including the upper bounds for
    // omitted prices. The full values are read separately from the tags.
    void read(ifstream& f,int i){
        uint32_t z=0;f.read((char*)&z,4);
        require(z<=work.size()&&bool(f.read((char*)work.data(),z)),"book frame");
        size_t count=2*(n-i)-1;
        codes.resize(count*(2+2*maxw));
        size_t sz=ZSTD_decompress(codes.data(),codes.size(),work.data(),z);
        require(!ZSTD_isError(sz)&&sz>=count,"decompress book");codes.resize(sz);
        size_t at=count,idx=0;
        auto next=[&](Offer& item){
            item.type=codes[idx++];item.d.fill(0);
            if(item.type<=192){
                // Multiples of 1/64 in X units. 36^5 is divisible by 64.
                unsigned v=item.type*(unsigned(radix)*unit/64);
                item.d[0]=v/radix;item.d[1]=v%radix;
            }else if(item.type==cash)item.d[0]=3*unit;
            else{
                require(item.type==literal&&at<sz,"ticket label");
                int w=codes[at++];
                require(w>0&&w<=maxw&&at+2*w<=sz,"literal length");
                memcpy(item.d.data(),codes.data()+at,2*w);at+=2*w;
                require(item.d[w-1]&&item.d[0]<3*unit,"literal price");
                for(int j=1;j<w;j++)require(item.d[j]<radix,"literal digit");
            }
        };
        for(int j=i;j<n;j++)next(left[j]);
        for(int j=i+1;j<n;j++)next(right[j]);
        require(at==sz,"trailing prices");
    }
};
struct Config{
    int n,men; // active limit and total original population
    bool center,dump=false;
    string path,mask,dir,query;
    U cap=14900000000ULL;
    int stop=0;
    bool resume=false;
    Config(int argc,char**argv,bool audit=false){
        if(argc<5)throw invalid_argument("vault N originals owned|center prefix [cap=MB] [mask=file] [dump] [stop=I] [resume]");
        n=stoi(argv[1]);men=stoi(argv[2]);
        center=string(argv[3])=="center";
        require((center||string(argv[3])=="owned")&&n>=1&&n<=men&&men<=15,"game");
        path=argv[4];dir=path+".io";
        for(int k=5+(audit?1:0);k<argc;k++){
            string x=argv[k];
            if(x.starts_with("cap="))cap=stoull(x.substr(4))*1000000;
            else if(x.starts_with("mask=")&&!center)mask=x.substr(5);
            else if(x.starts_with("query=")&&!audit)query=x.substr(6);
            else if(x=="dump"&&!audit)dump=true;
            else if(x.starts_with("stop=")&&!audit)stop=stoi(x.substr(5));
            else if(x=="resume"&&!audit)resume=true;
            else fail("unknown option");
        }
        require(query.empty()||(!resume&&!stop&&!dump),"query mode");
        require(!audit||argc>=6,"graph file required");
    }
    string base()const{return path+(center?".center":".owned");}
};
struct Scratch{
    string name;
    explicit Scratch(string s):name(s){
        require(filesystem::create_directory(name),"scratch directory exists");
    }
    ~Scratch(){
        // No recursive deletion. Leave interrupted spills for diagnosis.
        error_code ec;filesystem::remove(name,ec);
    }
};
}
