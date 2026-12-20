// High-precision contact iteration. A compressed matrix has a block for
// each pair of eight-side groups. The old block (B,A) supplies every
// no-hit lookup in the new (A,B) block. Overwrite it in place. Earlier
// hit tiles have saved partial-turn payoffs, including the zero-step case.
#include "factor_ops.hpp"
#include <omp.h>
#include <memory>
#include <fstream>
#include <cstdio>
namespace factor {
using T=uint64_t;
using Header=array<T,8>;
struct Place{T mask;U offset;};
inline void transpose(V (&x)[8]){
    V a[8],b[8];
    for(int k=0;k<8;k+=2){
        a[k]=_mm512_unpacklo_epi64(x[k],x[k+1]);
        a[k+1]=_mm512_unpackhi_epi64(x[k],x[k+1]);
    }
    for(int k:{0,1,4,5}){
        b[k]=_mm512_shuffle_i64x2(a[k],a[k+2],0x88);
        b[k+2]=_mm512_shuffle_i64x2(a[k],a[k+2],0xdd);
    }
    for(int k=0;k<4;k++){
        x[k]=_mm512_shuffle_i64x2(b[k],b[k+4],0x88);
        x[k+4]=_mm512_shuffle_i64x2(b[k],b[k+4],0xdd);
    }
}
struct Packed:Domain,Ops<T>{
    static constexpr T S=T(1)<<56;
    bool late;
    T bias,k=0;
    Size barCells,workCells;
    vector<Place> map;
    unique_ptr<Block[]> scratch;
    unique_ptr<T[]> grid;
    Packed(int n,bool single):Domain(n,8),late(single),bias((late?1:3)*S+1),
        barCells(Size(groups-first)*m),workCells(Size(omp_get_max_threads())*m){
        insist(live<UINT32_MAX&&(barCells-1)*19*8+7<INT32_MAX,"address range");
        cerr<<"sides="<<m<<" live="<<live<<" groups="<<groups<<" cached="<<groups-first
            <<" tasks=";
        for(auto &t:tasks)cerr<<t.size()<<",";
        cerr<<" grid="<<live*sizeof(T)<<" working="<<live*sizeof(T)+Size(groups)*groups*sizeof(Place)
            +(barCells+workCells)*sizeof(Block)<<" scale="<<S<<endl;
    }
    Header header(T i)const{return {0x32465344,T(n),late,i,S,bias,T(m),live};}
    void layout(){
        map.resize(groups*groups);
        vector<U> occ(8*groups),opp(8*groups);
        for(int a=1;a<m;a++){
            for(int p:side[a])if(0<p&&p<25){
                occ[a]|=1u<<p;
                opp[a]|=1u<<(25-p);
            }
        }
        #pragma omp parallel for
        for(int h=0;h<groups;h++)for(int g=0;g<groups;g++){
            T valid=0;
            for(int a=max(1,h*8);a<min(m,h*8+8);a++)
                for(int b=max(1,g*8);b<min(m,g*8+8);b++)
                    if(!(occ[a]&opp[b]))valid|=T(1)<<(8*(a%8)+b%8);
            map[h*groups+g].mask=valid;
        }
        U id=0;
        for(auto &place:map){
            place.offset=id;id+=popcount(place.mask);
        }
        insist(id==live,"live count");
        for(int i=0;i<groups;i++)for(int j=0;j<i;j++)
            insist(popcount(map[i*groups+j].mask)==popcount(map[j*groups+i].mask),"block sizes");
        grid.reset(new T[live+8]);
        // Some entirely invalid groups are skipped. Initialize once so
        // even unused lanes in a blended load have defined contents.
        scratch.reset(new Block[barCells+workCells]());
    }
    T *loc(int i,int j)const{return grid.get()+map[k%2?j*groups+i:i*groups+j].offset;}
    // External records have one value per live pair, ordered by (roller,
    // opponent) at either parity. The two transient layouts remain private.
    template<bool load>
    void transfer(conditional_t<load,ifstream,ofstream> &stream){
        vector<T> buffer(m*8);
        for(int h=0;h<groups;h++){
            int len[8]{},ptr[8]{},size=0;
            auto row=map.data()+h*groups;
            for(int g=0;g<groups;g++)for(int j=0;j<8;j++)
                len[j]+=popcount(uint8_t(row[g].mask>>(8*j)));
            for(int j=0;j<8;j++){ptr[j]=size;size+=len[j];}
            if constexpr(load){
                stream.read((char*)buffer.data(),size*sizeof(T));insist(bool(stream),"short grid");
                for(int i=0;i<size;i++)insist(buffer[i]>0&&buffer[i]<2*bias,"grid range");
            }
            for(int g=0;g<groups;g++){
                T* block=loc(h,g);
                for(int j=0;j<8;j++){
                    int n=popcount(uint8_t(row[g].mask>>(8*j)));
                    T* line=buffer.data()+ptr[j];
                    if constexpr(load)copy_n(line,n,block);
                    else copy_n(block,n,line);
                    ptr[j]+=n;block+=n;
                }
            }
            if constexpr(!load){
                stream.write((char*)buffer.data(),size*sizeof(T));insist(bool(stream),"write grid");
            }
        }
    }
    void save(const string &path){
        string tmp=path+".part";ofstream f(tmp,ios::binary);
        auto h=header(k);f.write((const char*)h.data(),sizeof h);
        transfer<false>(f);
        f.close();insist(f&&rename(tmp.c_str(),path.c_str())==0,"save");
    }
    void init(const string &file,bool coarse){
        layout();
        if(file.empty()){
            insist(!coarse,"coarse needs file");fill_n(grid.get(),live,T(1));return;
        }
        ifstream f(file,ios::binary);
        if(coarse){
            File h{};f.read((char*)h.data(),sizeof h);
            U scale=1u<<(late?28:27),offset=(late?1:3)*scale+1;
            File want={0x31465344,U(n),late,h[3],scale,offset,U(m),U((m+15)/16)};
            insist(h==want,"coarse header");k=h[3];
            vector<U> buf(16*m);
            for(int r=0;r<(m+15)/16;r++){
                f.read((char*)buf.data(),sizeof(U)*buf.size());insist(bool(f),"short coarse");
                for(int g=2*r;g<min(groups,2*r+2);g++)for(int i=0;i<groups;i++){
                    auto base=loc(i,g);
                    for(T mask=map[i*groups+g].mask;mask;mask&=mask-1){
                        int idx=countr_zero(mask);
                        U v=buf[16*(8*i+idx/8)+8*(g%2)+idx%8];
                        insist(v&&v<2*offset,"coarse range");
                        *base++=1+T(v-1)*(S/scale);
                    }
                }
            }
        }else{
            Header h{};f.read((char*)h.data(),sizeof h);k=h[3];
            insist(h==header(k),"header");transfer<true>(f);
        }
        insist(f.peek()==EOF,"surplus grid");
    }
    void tile(int g,bool up,T &peak,Size &count){
        Block *all=scratch.get();
        Block *local=all+(g>=first?Size(g-first)*m:barCells+Size(omp_get_thread_num())*m);
        Kernel calc(*this,g,late,bias,S,all,local);
        for(int h=0;h<groups;h++){
            T *base=loc(g,h),*in=base,*out=base;
            T used=map[g*groups+h].mask,result=map[h*groups+g].mask;
            count+=popcount(result);
            V x[8],diagonal[8];
            for(int i=0;i<8;i++){
                Mask valid=Mask(used>>(8*i));
                x[i]=_mm512_mask_expandloadu_epi64(lit(bias),valid,in);
                in+=popcount(valid);
            }
            if(g==h)copy_n(x,8,diagonal);
            transpose(x);
            for(int i=0;i<8;i++){
                int a=8*h+i;
                if(!a||a>=m)continue;
                Mask valid=Mask(result>>(8*i));
                if(!valid)continue;
                V old=_mm512_sub_epi64(lit(2*bias),x[i]);
                V v=calc.eval(a,turn[a],old,up,valid);
                _mm512_mask_compressstoreu_epi64(out,valid,v);
                if(g==h){
                    V gap=up?_mm512_sub_epi64(v,diagonal[i]):_mm512_sub_epi64(diagonal[i],v);
                    peak=max(peak,T(_mm512_mask_reduce_max_epu64(valid,gap)));
                }
                out+=popcount(valid);
            }
            insist(in==out,"overwrite length");
        }
    }
    T step(){
        T peak=0;Size count=0;
        bool up=!(k&1);
        for(const auto &group:tasks){
            #pragma omp parallel for schedule(dynamic,1) reduction(max:peak) reduction(+:count)
            for(int g:group)tile(g,up,peak,count);
        }
        insist(count==live&&peak<2*bias,"update check");
        k++;return peak;
    }
};
}
int main(int argc,char **argv)try{
    using namespace factor;
    insist(argc>=4,"factor_wide N outBase steps [late] [from=FILE] [coarse] [every=K] [plan]");
    string name=argv[2],file;
    int n=stoi(argv[1]),steps=stoi(argv[3]),every=0;
    bool late=false,plan=false,coarse=false;
    for(int i=4;i<argc;i++){
        string s=argv[i];
        if(s=="late")late=true;
        else if(s=="plan")plan=true;
        else if(s=="coarse")coarse=true;
        else if(s.starts_with("from="))file=s.substr(5);
        else if(s.starts_with("every="))every=stoi(s.substr(6));
        else throw runtime_error("option");
    }
    auto t=Clock::now();
    Packed g(n,late);
    if(plan)return 0;
    insist(steps>0&&every>=0,"run length");
    g.init(file,coarse);
    for(int i=1;i<=steps;i++){
        if(i==steps&&name!="-")g.save(name+".prev");
        auto before=Clock::now();
        T gap=g.step();
        auto now=Clock::now();
        cerr<<"step="<<g.k<<" diagonalWidth="<<gap<<" time="<<chrono::duration<double>(now-before).count()
            <<" total="<<chrono::duration<double>(now-t).count()<<endl;
        if(i==steps&&name!="-")g.save(name+".last");
        else if(every&&g.k%every==0&&name!="-")g.save(name+".save");
    }
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
