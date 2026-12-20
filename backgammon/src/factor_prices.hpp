#pragma once
#include "factor_men.hpp"
namespace factor_audit {
constexpr W scale=W(1)<<56;
struct Interval {W l,r;};
struct Flag {U at,mask;};
static_assert(sizeof(Flag)==8);
struct Prices:Catalog{
    bool single;
    W bias,live,last=0;
    unique_ptr<Interval[]> table;
    Prices(int n,bool late):Catalog(n),single(late),bias((single?1:3)*scale+1),
        live(array<W,5>{0,601,106552,7953353,339136154}[n]){}
    bool legal(int a,int b)const{return !(man[a].conflict&man[b].occupied);}
    U end(int y)const{return man[y].count[0]?0:man[y].rear>=19?2:1;}
    U child(int a,int b)const{return a?b*m+a:end(b);}
    W load(const string &path){
        ifstream f(path,ios::binary);
        array<W,8> h{};
        f.read((char*)h.data(),sizeof h);
        array<W,8> want{0x32465344,W(n),single,h[3],scale,bias,W(m),live};
        need(h==want,"header");
        vector<W> buf(m);
        W read=0;
        for(int a=1;a<m;a++){
            int len=0;
            for(int b=1;b<m;b++)len+=legal(a,b);
            f.read((char*)buf.data(),len*sizeof(W));
            need(bool(f),"truncated grid");
            int j=0;
            for(int b=1;b<m;b++)if(legal(a,b)){
                auto value=buf[j++];
                need(value&&value<2*bias,"value range");
                auto &entry=table[W(a)*m+b];
                (h[3]%2?entry.r:entry.l)=value;
            }
            read+=j;
        }
        need(read==live&&f.peek()==EOF,"grid length");
        return h[3];
    }
    void open(const string &path){
        table.reset(new Interval[W(m)*m]);
        W old=load(path+".prev");last=load(path+".last");
        need(last>0&&last==old+1,"not consecutive");
        for(int i=0;i<3;i++){
            W price=bias-(single?1:i+1)*scale;
            table[i]={price,price};
        }
    }
};
}
