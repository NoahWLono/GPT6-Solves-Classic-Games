#pragma once
// A diagonal traversal of a two-right home game. A stripe of future
// rollers is needed in full by a known sequence of parents. In between,
// just one record is consumed at every row. Evict the suffix starting at
// the next full use. Never evict a record before a single-row use.
#include "bear.hpp"
#include <array>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <filesystem>
#include <set>
#include <sys/mman.h>
#include <unistd.h>
#include <openssl/evp.h>
namespace stripe {
using namespace std;
using bg::Id;
using bg::Edges;
using Word=uint16_t;
using U=uint64_t;
using Bytes=vector<unsigned char>;
using Hash=array<unsigned char,32>;
constexpr int radix=46656,unit=1296,maxw=24;
static_assert(endian::native==endian::little);
[[noreturn]] inline void fail(const char*m){throw runtime_error(m);}
inline void require(bool b,const char*m){if(!b)[[unlikely]]fail(m);}
inline Hash hash(const unsigned char* x,size_t n){
    Hash h{};unsigned s=0;
    require(EVP_Digest(x,n,h.data(),&s,EVP_sha256(),nullptr)&&s==32,"hash");
    return h;
}
inline int width(int d){return 2*d/3+1;}
inline int trim(const Word *p,int w){
    while(w&&p[w-1]==0)--w;
    return w;
}
struct Packed{
    Bytes bytes;
    size_t at=0;
    void append(const void *p,int len){
        const auto *b=static_cast<const unsigned char*>(p);
        bytes.insert(bytes.end(),b,b+len);
    }
    void take(void *p,int len){
        require(at+len<=bytes.size(),"short stripe");
        memcpy(p,bytes.data()+at,len);at+=len;
    }
    void pack(const Word *p,int n,int w){
        bytes.clear();bytes.reserve(size_t(4*w+2)*n);
        for(int j=0;j<n;++j,p+=w*2){
            for(int z=0;z<2;z++){
                auto v=p+z*w;
                int t=trim(v,w);
                if(t==0)bytes.push_back(0);
                else if(t==1&&v[0]%unit==0)bytes.push_back(32+v[0]/unit);
                else if(z&&memcmp(p,v,2*w)==0)bytes.push_back(255);
                else{bytes.push_back(t);append(v,t*2);}
            }
        }
    }
    void unpack(Word *p,int n,int w){
        at=0;memset(p,0,size_t(n)*4*w);
        for(int j=0;j<n;++j,p+=w*2){
            for(int z=0;z<2;z++){
                int t=bytes.at(at++);
                auto v=p+z*w;
                if(t<=w){if(t)take(v,2*t);}
                else if(t==255&&z)memcpy(v,p,2*w);
                else if(t>=33&&t<=36)v[0]=(t-32)*unit;
                else fail("bad length");
            }
        }
        require(at==bytes.size(),"stripe trailing data");
    }
};
// For a given graph the division into hot and cold columns depends only
// on available RAM and the depth bound. The same planner can run dry.
struct Access{Id k,after;};
struct Schedule{
    int n;
    vector<int> widths,first,last;
    vector<vector<Access>> use;
    Schedule(const vector<Edges>&g,const vector<int>&d):n(g.size()),
        widths(n),first(n),last(n),use(n){
        require(n>=2&&n<=54264&&n==int(d.size()),"size");
        for(int i=n-1;i>=1;--i){
            widths[i]=width(d[i]);
            require(widths[i]<=maxw,"too many limbs");
            for(const auto& r:g[i])for(int k:r)if(k&&first[k]!=i){
                require(k<i,"topological order");
                if(!last[k])last[k]=i;
                use[i].push_back({Id(k),Id(first[k])});
                first[k]=i;
            }
        }
        widths[0]=1;
    }
};
struct Block{
    Word *mem=nullptr;
    int start=0,w=0;
    size_t size=0,dropped=0;
    U disk=0;
    Hash digest{};
    void create(int i,int n,int width){
        start=i+1;w=width;
        size=(size_t(n-start)*w*4+4095)/4096*4096;
        if(!size)return;
        mem=(Word*)mmap(nullptr,size,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        require(mem!=MAP_FAILED,"allocate stripe");
        require(!madvise(mem,size,MADV_NOHUGEPAGE),"advise stripe");
    }
    Word *get(int j)const{return mem+size_t(j-start)*w*2;}
    void dispose(int i){
        if(!mem||i<start)return;
        size_t b=size_t(i+1-start)*w*4/4096*4096;
        if(b>dropped){
            require(b<=size&&!madvise((char*)mem+dropped,b-dropped,MADV_DONTNEED),"discard");
            dropped=b;
        }
    }
    void freeze(int j){
        size_t offset=(size_t(j-start)*w*4+4095)/4096*4096;
        if(offset<size)require(!madvise((char*)mem+offset,size-offset,MADV_DONTNEED),"evict");
    }
    void release(){
        if(mem){require(!munmap(mem,size),"unmap stripe");mem=nullptr;}
    }
};
struct Cache{
    const Schedule& a;
    const int n;
    U cap;
    string prefix;
    bool dry;
    vector<Block> c;
    set<pair<int,int>> hot;
    U ram=0,step=0,disk=0,io=0,spills=0,peak=0,high=0;
    Packed tmp;
    Cache(const Schedule& schedule,U limit,string directory,bool plan=false):
        a(schedule),n(a.n),cap(limit),prefix(directory),dry(plan),c(n){
        if(!dry){
            require(sysconf(_SC_PAGESIZE)==4096,"page size");
            c[0].create(0,n,1);
        }
    }
    ~Cache(){for(auto &x:c)if(x.mem)munmap(x.mem,x.size);}
    U stride(int k)const{return 4*a.widths[k];}
    U suffix(int k,int t)const{return U(n-t)*stride(k);}
    string path(int k)const{return prefix+"/part"+to_string(k);}
    void evict(int i){
        require(!hot.empty()&&hot.rbegin()->first>i,"RAM budget too small");
        auto [t,k]=*hot.rbegin();
        hot.erase(prev(hot.end()));
        Block &b=c[k];require(!b.disk,"already evicted");
        U z=suffix(k,t);
        if(!dry){
            tmp.pack(b.get(t),n-t,b.w);
            b.digest=hash((const unsigned char*)b.get(t),z);
            b.disk=tmp.bytes.size();
            ofstream file(path(k),ios::binary);
            file.write((const char*)tmp.bytes.data(),b.disk);
            file.close();require(bool(file),"spill write (check free space)");
            b.freeze(t);
        }else b.disk=z;
        require(ram>=z,"RAM accounting");
        ram-=z;disk+=b.disk;io+=b.disk;spills++;
        peak=max(peak,disk);
    }
    void warm(int i,int k){
        Block &b=c[k];
        if(!b.disk){
            require(hot.erase({i,k})==1,"hot stripe index");return;
        }
        if(!dry){
            ifstream file(path(k),ios::binary);tmp.bytes.resize(b.disk);
            require(bool(file.read((char*)tmp.bytes.data(),b.disk))&&file.peek()==EOF,"spill read");
            file.close();
            tmp.unpack(b.get(i),n-i,b.w);
            require(b.digest==hash((const unsigned char*)b.get(i),suffix(k,i)),"damaged spill");
            require(!remove(path(k).c_str()),"spill cleanup");
        }
        disk-=b.disk;b.disk=0;
    }
    void begin(int i){
        U extra=a.first[i]?suffix(i,i+1):0;
        for(auto [k,later]:a.use[i])if(c[k].disk)extra+=suffix(k,i);
        while(ram+extra>cap)evict(i);
        for(auto [k,later]:a.use[i])warm(i,k);
        if(!dry&&a.first[i])c[i].create(i,n,a.widths[i]);
        ram+=extra;high=max(high,ram);
    }
    void end(int i){
        require(ram>=step,"consume");ram-=step;
        for(auto [k,later]:a.use[i]){
            if(later)hot.insert({later,k});
            else{
                if(!dry)c[k].release();
                require(ram>=suffix(k,i+1)&&step>=stride(k),"retire");
                ram-=suffix(k,i+1);step-=stride(k);
            }
        }
        if(a.first[i]){
            step+=stride(i);hot.insert({a.first[i],i});
        }
        if(!dry&&i%64==0)for(int k=1;k<i;k++)c[k].dispose(i);
    }
    void close(){
        require(!ram&&!step&&!disk&&hot.empty(),"cache not empty");
    }
};
}
