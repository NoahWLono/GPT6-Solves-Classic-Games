#pragma once
#include "pricebook.hpp"
namespace stripe {
// At a planned cut without evictions, the hot working set plus row and
// book offsets completely determine continuation. More space is needed to
// write a second snapshot before an old one can be atomically replaced.
struct Snapshot {
    array<U,12> h;
    Snapshot(const Config& conf,const Schedule& a):
        h{0x494353444f55424cULL,U(a.n),U(conf.men),U(conf.center),U(conf.dump),
          U(!conf.mask.empty()),0,0,0,0,0,0}{}
    int row()const{return int(h[6]);}
    U &offset(){return h[7];}
    U &exact(){return h[8];}
    U &passed(){return h[9];}
    U &omitted(){return h[10];}
    U &forced(){return h[11];}
    void save(const Config& conf,Cache& c,int i){
        require(c.disk==0,"choose an unspilled checkpoint outside the peak");
        h[6]=i;
        auto name=conf.base()+".state";
        ofstream file(name+".tmp",ios::binary);
        RowHash digest;digest.start();
        auto emit=[&](const void *p,size_t n){
            file.write((const char*)p,n);digest.add(p,n);
            require(bool(file),"write snapshot");
        };
        emit(h.data(),sizeof(h));
        for(int k=1;k<=i;k++)if(c.a.last[k]>i){
            Word *p=c.c[k].get(i+1);
            c.tmp.pack(p,c.n-i-1,c.a.widths[k]);
            uint32_t z=c.tmp.bytes.size();
            emit(&z,4);emit(c.tmp.bytes.data(),z);
        }
        auto sum=digest.finish();
        file.write((const char*)sum.data(),sum.size());
        file.close();
        require(file&&!rename((name+".tmp").c_str(),name.c_str()),"finish snapshot");
    }
    void load(const Config& conf,Cache& c){
        ifstream file(conf.base()+".state",ios::binary);
        RowHash digest;digest.start();
        auto take=[&](void *p,size_t n){
            require(bool(file.read((char*)p,n)),"short snapshot");
            digest.add(p,n);
        };
        auto need=h;
        take(h.data(),sizeof(h));
        for(int i=0;i<6;i++)require(h[i]==need[i],"snapshot incompatible");
        require(h[6]>0&&h[6]<U(c.n-1),"snapshot index");
        int i=row();
        auto next=c.a.first;
        for(int j=1;j<=i;j++)for(auto [k,t]:c.a.use[j])next[k]=t;
        for(int k=1;k<=i;k++)if(c.a.last[k]>i){
            auto &b=c.c[k];
            c.ram+=c.suffix(k,i+1);c.step+=c.stride(k);
            require(c.ram<=c.cap&&next[k]>i,"insufficient memory for restart");
            b.create(k,c.n,c.a.widths[k]);
            b.dropped=size_t(i-k)*b.w*4/4096*4096;
            uint32_t z;take(&z,4);
            require(z<=size_t(c.n-i-1)*(4*b.w+2),"stripe size");
            c.tmp.bytes.resize(z);take(c.tmp.bytes.data(),z);
            c.tmp.unpack(b.get(i+1),c.n-i-1,b.w);
            c.hot.insert({next[k],k});
        }
        Hash check;
        require(bool(file.read((char*)check.data(),check.size()))&&
            file.peek()==EOF&&check==digest.finish(),"snapshot checksum");
        auto cut=[](string file,U pos){
            require(filesystem::file_size(file)>=pos,"missing output prefix");
            filesystem::resize_file(file,pos);
        };
        cut(conf.base()+".rows",U(i)*32);
        if(!conf.center)cut(conf.path+".book",offset());
        if(conf.dump)cut(conf.base()+".full",before(i+1,c.n)*sizeof(Pair));
    }
};
}
