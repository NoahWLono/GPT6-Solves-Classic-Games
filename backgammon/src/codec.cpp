#include "codec.hpp"
template<class T> void pack(Format h,string raw,string path,Source *reference=nullptr) {
    h.validate();
    if(raw!="-")check(filesystem::file_size(raw)==h.raw(),"raw length");
    check(!filesystem::exists(path),"output exists");
    ifstream input;
    if(raw!="-")input.open(raw,ios::binary);
    istream &in=raw=="-"?cin:input;
    ofstream out(path,ios::binary);
    vector<uint64_t> off(h.rows()*h.cols()+1);
    out.write((char*)&h,16);out.write((char*)off.data(),8*off.size());
    vector<T> slab(H*h.n*h.fields);
    vector<T> base(reference ? slab.size() : 0);
    vector<Buf> parts(h.cols());
    int idx=0;
    for(int j=0;j<int(h.n);j+=H){
        int m=min(H,int(h.n)-j);
        check(bool(in.read((char*)slab.data(),size_t(m)*h.n*h.fields*sizeof(T))),"read");
        if(reference) {
            reference->readRows(j,base);
            size_t count=size_t(m)*h.n*h.fields;
            for(size_t i=0;i<count;++i) slab[i]=T(slab[i]-base[i]);
        }
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<int(h.n);i+=W)
            parts[i/W]=encode(slab.data()+i*h.fields,m,min(W,int(h.n)-i),h.n,h.fields);
        for(auto &part:parts) {
            off.at(idx++)=out.tellp();
            out.write((char*)part.data(),part.size());
            check(bool(out),"write");
        }
        if(j%4096==0) cerr<<"row="<<j<<" bytes="<<out.tellp()<<'\n';
    }
    if(raw=="-")check(in.peek()==EOF,"extra raw input");
    off.at(idx)=out.tellp();
    out.seekp(16);
    out.write((char*)off.data(),off.size()*8);
    out.close();
    check(bool(out),"close");
    cerr<<"raw="<<h.raw()<<" coded="<<off.back()<<" tiles="<<idx<<'\n';
}

int main(int argc,char **argv) try {
    if(argc==7 && string(argv[1])=="pack") {
        Format h{magic,unsigned(stoul(argv[2])),unsigned(stoul(argv[3])),unsigned(stoul(argv[4]))};
        h.validate();
        if(h.word==2) pack<uint16_t>(h,argv[5],argv[6]);else pack<uint32_t>(h,argv[5],argv[6]);
    } else if(argc==5 && string(argv[1])=="delta-pack") {
        Source base(argv[2]);
        if(base.h.word==2)pack<uint16_t>(base.h,argv[3],argv[4],&base);
        else pack<uint32_t>(base.h,argv[3],argv[4],&base);
    } else if(argc==4 && string(argv[1])=="delta-unpack") {
        Source base(argv[2]),delta(argv[3]);
        if(delta.h.word==2)delta.unpack<uint16_t>(&base);
        else delta.unpack<uint32_t>(&base);
    } else if(argc==3 && string(argv[1])=="unpack") {
        Source s(argv[2]);
        if(s.h.word==2)s.unpack<uint16_t>();else s.unpack<uint32_t>();
    } else if(argc==3 && string(argv[1])=="stream") {
        Source s(argv[2]);
        if(s.h.word==2)s.stream<uint16_t>();else s.stream<uint32_t>();
    } else if(argc==5 && string(argv[1])=="get") {
        Source s(argv[2]);
        unsigned a=stoul(argv[3]),b=stoul(argv[4]);
        if(s.h.word==2)s.get<uint16_t>(a,b);else s.get<uint32_t>(a,b);
    } else throw invalid_argument("codec pack N word fields raw file | unpack file | get file column row | stream file | delta-pack base raw delta | delta-unpack base delta");
} catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
