// Two alternating owned rights, or a single cubeless field for comparison.
// Each field changes its block orientation in place on every update.
// The bar cache is reused across fields. See docs/rights.md.
#include "factor_ops.hpp"
#include <fstream>
#include <memory>
#include <omp.h>
#include <cstdio>
#include <utility>
namespace factor {
using Header=array<Size,8>;
template<int N>
inline void transpose(V (&x)[N]){
    static_assert(N==8||N==16);
    V a[N],b[N];
    if constexpr(N==16){
        #pragma GCC unroll 8
        for(int k=0;k<N;k+=2){
            a[k]=_mm512_unpacklo_epi32(x[k],x[k+1]);
            a[k+1]=_mm512_unpackhi_epi32(x[k],x[k+1]);
        }
        #pragma GCC unroll 4
        for(int k=0;k<N;k+=4){
            b[k]=_mm512_unpacklo_epi64(a[k],a[k+2]);
            b[k+1]=_mm512_unpackhi_epi64(a[k],a[k+2]);
            b[k+2]=_mm512_unpacklo_epi64(a[k+1],a[k+3]);
            b[k+3]=_mm512_unpackhi_epi64(a[k+1],a[k+3]);
        }
    }else{
        for(int k=0;k<N;k+=2){
            b[k]=_mm512_unpacklo_epi64(x[k],x[k+1]);
            b[k+1]=_mm512_unpackhi_epi64(x[k],x[k+1]);
        }
    }
    constexpr int s=N/4;
    #pragma GCC unroll 2
    for(int k=0;k<N;k+=2*s){
        #pragma GCC unroll 4
        for(int j=0;j<s;j++){
            a[k+j]=_mm512_shuffle_i64x2(b[k+j],b[k+j+s],0x88);
            a[k+j+s]=_mm512_shuffle_i64x2(b[k+j],b[k+j+s],0xdd);
        }
    }
    #pragma GCC unroll 8
    for(int k=0;k<2*s;k++){
        x[k]=_mm512_shuffle_i64x2(a[k],a[k+2*s],0x88);
        x[k+2*s]=_mm512_shuffle_i64x2(a[k],a[k+2*s],0xdd);
    }
}
template<class T>struct Coupled:Domain{
    static constexpr bool wide=sizeof(T)==8;
    static constexpr bool sparse=wide;
    using Core=Ops<T,sparse>;
    using Block=typename Core::Block;
    using Kernel=typename Core::Kernel;
    using Mask=typename Core::Mask;
    static constexpr int N=Core::slots;
    static constexpr auto lit=Core::lit;
    struct Place{Mask row[N];U offset;};
    bool late,plain;
    T S,bias;
    Size k=0,numBars,workers;
    vector<Place> map;
    vector<U> directory;
    unique_ptr<Block[]> scratch;
    unique_ptr<T[]> A,B;
    Coupled(int n,bool single,bool naked):Domain(n,N),late(single),plain(naked),
        S(T(1)<<(wide?56:late?28:27)),bias((late?1:3)*S+1),
        numBars(Size(groups-first)*m),workers(Size(omp_get_max_threads())*m){
        insist(live<UINT32_MAX&&(numBars-1)*19*N+N-1<INT32_MAX,"index limit");
        Size regular=numBars;
        if constexpr(sparse){
            directory.resize(numBars);
            U p=1;  // Never write to the inactive sentinel.
            Block leaf;
            for(int g=first;g<groups;++g){
                Kernel kernel(*this,g,late,bias,S,nullptr,&leaf);
                for(int a=0;a<m;a++)if(kernel.valid(turn[a]))
                    directory[Size(g-first)*m+a]=p++;
            }
            numBars=p;
        }
        Size grids=(plain?1:2)*live*sizeof(T);
        cerr<<"sides="<<m<<" live="<<live<<" lanes="<<N<<" tiles="<<groups
            <<" barCache="<<numBars<<"/"<<regular<<" grids="<<grids
            <<" working="<<grids+Size(groups)*groups*sizeof(Place)+directory.size()*sizeof(U)
                               +(numBars+workers)*sizeof(Block)
            <<" scale="<<S<<" workers="<<omp_get_max_threads()<<" late="<<late<<" plain="<<plain<<endl;
    }
    Header header(Size iteration,bool small)const{
        return {0x31525344,Size(n),late,iteration,small?Size(1)<<(late?28:27):S,Size(m),live,plain};
    }
    void layout(){
        map.resize(groups*groups);
        vector<U> occ(N*groups),opp(N*groups);
        for(int a=1;a<m;a++)for(int p:side[a])if(0<p&&p<25){
            occ[a]|=1u<<p;
            opp[a]|=1u<<(25-p);
        }
        #pragma omp parallel for
        for(int h=0;h<groups;h++)for(int g=0;g<groups;g++){
            auto &w=map[h*groups+g];
            for(int a=max(1,h*N);a<min(m,h*N+N);a++){
                unsigned mask=0;
                for(int b=max(1,g*N);b<min(m,g*N+N);b++)
                    if(!(occ[a]&opp[b]))mask|=1u<<(b%N);
                w.row[a%N]=Mask(mask);
            }
        }
        U id=0;
        for(auto &p:map){
            p.offset=id;
            for(auto q:p.row)id+=popcount(q);
        }
        insist(id==live,"pair count");
        A.reset(new T[live+N]);
        if(!plain)B.reset(new T[live+N]);
        scratch.reset(new Block[numBars+workers]());
    }
    U where(int h,int g)const{return map[k%2?g*groups+h:h*groups+g].offset;}
    // Canonical order for every precision, field and parity. A file can
    // serve as an exact restart or as the input for a precision increase.
    template<class Word,bool input>
    void transfer(conditional_t<input,ifstream,ofstream> &stream,T *grid,T multiplier=1){
        vector<Word> buffer(m*N);
        for(int h=0;h<groups;h++){
            U len[N]{},ptr[N]{},size=0;
            auto row=map.data()+h*groups;
            for(int g=0;g<groups;g++)for(int j=0;j<N;j++)
                len[j]+=popcount(row[g].row[j]);
            for(int j=0;j<N;j++){ptr[j]=size;size+=len[j];}
            if constexpr(input){
                stream.read((char*)buffer.data(),size*sizeof(Word));insist(bool(stream),"short grid");
                for(U i=0;i<size;i++)insist(buffer[i]>0&&buffer[i]<=1+2*((bias-1)/multiplier),"grid range");
            }
            for(int g=0;g<groups;g++){
                T* block=grid+where(h,g);
                for(int j=0;j<N;j++){
                    int n=popcount(row[g].row[j]);
                    Word* line=buffer.data()+ptr[j];
                    if constexpr(input){
                        for(int i=0;i<n;i++)block[i]=1+T(line[i]-1)*multiplier;
                    }else copy_n(block,n,line);
                    ptr[j]+=n;block+=n;
                }
            }
            if constexpr(!input){
                stream.write((char*)buffer.data(),size*sizeof(Word));insist(bool(stream),"grid write");
            }
        }
    }
    void save(const string &path){
        string tmp=path+".part";ofstream f(tmp,ios::binary);
        auto h=header(k,false);f.write((const char*)h.data(),sizeof h);
        transfer<T,false>(f,A.get());
        if(!plain)transfer<T,false>(f,B.get());
        f.close();insist(f&&rename(tmp.c_str(),path.c_str())==0,"save");
    }
    void init(const string &file){
        layout();
        if(file.empty()){
            fill_n(A.get(),live,T(1));
            if(!plain)fill_n(B.get(),live,T(1));
            return;
        }
        ifstream f(file,ios::binary);
        Header h{};f.read((char*)h.data(),sizeof h);
        k=h[3];
        if(h==header(k,false)){
            transfer<T,true>(f,A.get());
            if(!plain)transfer<T,true>(f,B.get());
        }else{
            insist(wide&&h==header(k,true),"header");
            transfer<U,true>(f,A.get(),S/h[4]);
            if(!plain)transfer<U,true>(f,B.get(),S/h[4]);
        }
        insist(f.peek()==EOF,"surplus data");
    }
    static inline V expand(Mask m,const T *z,T initial){
        if constexpr(wide)return _mm512_mask_expandloadu_epi64(lit(initial),m,z);
        else return _mm512_mask_expandloadu_epi32(lit(initial),m,z);
    }
    static inline void store(T *dest,Mask m,V x){
        if constexpr(wide)_mm512_mask_compressstoreu_epi64(dest,m,x);
        else _mm512_mask_compressstoreu_epi32(dest,m,x);
    }
    static inline V sub(V a,V b){
        if constexpr(wide)return _mm512_sub_epi64(a,b);
        else return _mm512_sub_epi32(a,b);
    }
    inline V offer(V y)const{
        // centered y is the new A. A doubled loss below the minimum
        // reward can safely be clipped before taking max with a roll.
        V q=sub(Core::add(y,y),lit(bias));
        if constexpr(wide)return _mm512_min_epi64(lit(S+bias),_mm512_max_epi64(lit(1),q));
        else return _mm512_min_epi32(lit(S+bias),_mm512_max_epi32(lit(1),q));
    }
    void tile(int g,T *grid,const T *opp,bool up,T& peak,Size &count){
        Block *all=scratch.get();
        Block *local=all+(!sparse&&g>=first?Size(g-first)*m:numBars+Size(omp_get_thread_num())*m);
        Kernel calc(*this,g,late,bias,S,all,local);
        const U *slice=nullptr;
        if constexpr(sparse){
            calc.directory=directory.data();
            if(g>=first){
                slice=directory.data()+Size(g-first)*m;
                insist(slice[0]>0,"missing terminal");all[slice[0]]=local[0];
            }
        }
        for(int h=0;h<groups;h++){
            U offset=where(g,h);
            T *base=grid+offset,*in=base,*out=base;
            const auto &take=map[g*groups+h], &give=map[h*groups+g];
            V x[N],diagonal[N];
            for(int i=0;i<N;i++){
                Mask v=take.row[i];
                x[i]=expand(v,in,bias);
                in+=popcount(v);
            }
            if(g==h&&plain)copy_n(x,N,diagonal);
            transpose(x);
            for(int i=0;i<N;i++){
                int a=N*h+i;
                Mask valid=give.row[i];
                if(!valid)continue;
                V old=sub(lit(2*bias),x[i]);
                V v=calc.eval(a,turn[a],old,up,valid);
                if constexpr(sparse)if(slice){
                    insist(slice[a]>0,"missing block");
                    all[slice[a]]=local[a];
                }
                // B update reads A' in its new orientation.
                if(opp)v=Core::high(v,offer(expand(valid,opp+(out-grid),bias)));
                store(out,valid,v);
                if(g==h&&plain){
                    V gap=up?sub(v,diagonal[i]):sub(diagonal[i],v);
                    if constexpr(wide)peak=max(peak,T(_mm512_mask_reduce_max_epu64(valid,gap)));
                    else peak=max(peak,T(_mm512_mask_reduce_max_epu32(valid,gap)));
                }
                count+=popcount(valid);out+=popcount(valid);
            }
            insist(in==out,"block length");
        }
    }
    T field(T *grid,const T *opp){
        T peak=0;Size count=0;
        bool up=!(k&1);
        for(const auto &group:tasks){
            #pragma omp parallel for schedule(dynamic,1) reduction(max:peak) reduction(+:count)
            for(int g:group)tile(g,grid,opp,up,peak,count);
        }
        insist(count==live&&peak<2*bias,"update check");
        return peak;
    }
    void step(){
        if(plain){
            auto width=field(A.get(),nullptr);
            cerr<<" diagonalWidth="<<width;
        }else{
            field(B.get(),nullptr);
            field(A.get(),B.get());
            A.swap(B);
        }
        k++;
    }
};
template<class T>
void run(int n,bool late,bool plain,bool plan,const string &name,const string &file,
         int steps,int every,bool pair){
    auto t=Clock::now();
    Coupled<T> g(n,late,plain);
    if(plan)return;
    insist(steps>0&&every>=0,"length");
    g.init(file);
    for(int i=1;i<=steps;i++){
        if(i==steps&&pair&&name!="-")g.save(name+".prev");
        auto before=Clock::now();
        cerr<<"step="<<g.k+1;
        g.step();
        auto now=Clock::now();
        cerr<<" time="<<chrono::duration<double>(now-before).count()
            <<" total="<<chrono::duration<double>(now-t).count()<<endl;
        if(name!="-"&&(i==steps||(every&&g.k%every==0)))g.save(name+".last");
    }
}
}
int main(int argc,char **argv)try{
    using namespace factor;
    insist(argc>=4,"factor_rights N outBase steps [late] [plain] [wide] [from=FILE] [every=K] [pair] [plan]");
    string name=argv[2],file;
    int n=stoi(argv[1]),steps=stoi(argv[3]),every=0;
    bool late=false,plan=false,plain=false,wide=false,pair=false;
    for(int i=4;i<argc;i++){
        string s=argv[i];
        if(s=="late")late=true;
        else if(s=="plan")plan=true;
        else if(s=="plain")plain=true;
        else if(s=="wide")wide=true;
        else if(s=="pair")pair=true;
        else if(s.starts_with("from="))file=s.substr(5);
        else if(s.starts_with("every="))every=stoi(s.substr(6));
        else throw runtime_error("option");
    }
    if(wide)run<Size>(n,late,plain,plan,name,file,steps,every,pair);
    else run<U>(n,late,plain,plan,name,file,steps,every,pair);
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
