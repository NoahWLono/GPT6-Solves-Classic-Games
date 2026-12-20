// One centered right. The offer uses the corresponding endpoint of a
// fixed A interval. Store that interval as one word plus a byte.
#include "factor_grid.hpp"
namespace factor {
template<class T>struct Center:Coupled<T>{
    using Grid=Coupled<T>;
    using Mask=typename Grid::Mask;
    using Core=typename Grid::Core;
    using Grid::n; using Grid::m; using Grid::live; using Grid::k; using Grid::S;
    using Grid::bias;using Grid::A;using Grid::B;using Grid::N;using Grid::wide;
    using Grid::lit;using Grid::expand;
    bool originalLate,jacoby;
    unique_ptr<uint8_t[]> width;
    Center(int n,bool single,bool jac):Grid(n,single,true),originalLate(single),jacoby(jac){
        // Jacoby changes only terminal awards. Retain the original
        // scaling to avoid rounding after a double.
        this->late=single||jac;
        cerr<<"ownerExtra="<<live*(1+sizeof(T))<<" jacoby="<<jac<<endl;
    }
    Header expected(Size turn,Size unit)const{
        return {0x31435344,Size(n),originalLate,turn,unit,Size(m),live,Size(jacoby?3:2)};
    }
    Size owner(const string& path,T* dest,int parity){
        ifstream f(path,ios::binary|ios::ate);
        insist(f&&f.tellg()==streamoff(64+2*live*sizeof(T)),"owner grid length");
        f.seekg(0);Header h{};f.read((char*)h.data(),64);
        Header want{0x31525344,Size(n),originalLate,h[3],S,Size(m),live,0};
        insist(f&&h==want&&h[3]%2==Size(parity),"owner header");
        this->template transfer<T,true>(f,dest);
        return h[3];
    }
    void prepare(const string& root,const string& from){
        this->layout();
        B.reset(new T[live+N]);
        width.reset(new uint8_t[live+N]());
        Size a=owner(root+".last",B.get(),0);
        Size b=owner(root+".prev",A.get(),1);
        insist(a&&a==b+1,"owner steps");
        T gap=0;
        #pragma omp parallel for reduction(max:gap)
        for(Size j=0;j<live;j++){
            T d=A[j]-B[j];gap=max(gap,d);width[j]=uint8_t(d);
        }
        insist(gap<256,"owner spread");
        cerr<<"ownerStep="<<a<<" ownerWidth="<<gap<<endl;
        if(from.empty()){fill_n(A.get(),live,T(1));return;}
        ifstream f(from,ios::binary);Header h{};f.read((char*)h.data(),64);
        k=h[3];Size small=Size(1)<<(originalLate?28:27);
        if(h==expected(k,S))this->template transfer<T,true>(f,A.get());
        else{
            insist(wide&&h==expected(k,small),"center header");
            this->template transfer<U,true>(f,A.get(),S/small);
        }
        insist(f.peek()==EOF,"center surplus");
    }
    void save(const string& path){
        string part=path+".part";ofstream f(part,ios::binary);
        auto h=expected(k,S);f.write((const char*)h.data(),64);
        this->template transfer<T,false>(f,A.get());
        f.close();insist(f&&rename(part.c_str(),path.c_str())==0,"center save");
    }
    T step(){
        bool up=!(k%2);
        auto offer=[&](V v,Mask valid,U logical,U,T&,Size&){
            V u=expand(valid,B.get()+logical,bias);
            if(up){
                V w;
                if constexpr(wide){
                    auto z=_mm_loadl_epi64((const __m128i*)(width.get()+logical));
                    w=_mm512_maskz_expand_epi64(valid,_mm512_cvtepu8_epi64(z));
                }else{
                    auto z=_mm_loadu_si128((const __m128i*)(width.get()+logical));
                    w=_mm512_maskz_expand_epi32(valid,_mm512_cvtepu8_epi32(z));
                }
                u=Core::add(u,w);
            }
            return Core::high(v,this->offer(u));
        };
        Size unused=0;
        T gap=this->transform(A.get(),nullptr,up,offer,unused);
        k++;return gap;
    }
    void run(const string& root,const string& name,const string& from,int steps,int every,bool pair){
        auto start=Clock::now();
        prepare(root,from);
        for(int i=1;i<=steps;i++){
            if(i==steps&&pair&&name!="-")save(name+".prev");
            auto time=Clock::now();
            T gap=step();
            auto now=Clock::now();
            cerr<<"step="<<k<<" diagonalWidth="<<gap<<" elapsed="<<chrono::duration<double>(now-time).count()
                <<" total="<<chrono::duration<double>(now-start).count()<<endl;
            if(name!="-"&&(i==steps||(every&&k%every==0)))save(name+".last");
        }
    }
};
}
int main(int argc,char** argv)try{
    using namespace factor;
    insist(argc>=5,"factor_center N owner base steps [late] [jacoby] [wide] [pair] [from=FILE] [every=K] [plan]");
    int n=stoi(argv[1]),steps=stoi(argv[4]),every=0;
    string from;
    bool late=false,jac=false,wide=false,pair=false,plan=false;
    for(int i=5;i<argc;i++){
        string s=argv[i];
        if(s=="late")late=true;
        else if(s=="jacoby")jac=true;
        else if(s=="wide")wide=true;
        else if(s=="plan")plan=true;
        else if(s=="pair")pair=true;
        else if(s.starts_with("from="))from=s.substr(5);
        else if(s.starts_with("every="))every=stoi(s.substr(6));
        else throw runtime_error("option");
    }
    insist((steps>0||plan)&&every>=0,"iteration range");
    auto launch=[&]<class T>(){
        Center<T> c(n,late,jac);
        if(!plan)c.run(argv[2],argv[3],from,steps,every,pair);
    };
    if(wide)launch.template operator()<Size>();else launch.template operator()<U>();
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
