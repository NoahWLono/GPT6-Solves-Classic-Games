// Lossless DSCH1 table codec. Save whole bar/reversed-pass prices.
// Else store only the two nonnegative slacks in the outward Bellman
// inequalities. Verify digests and use check_chapters separately.
#include "score_rules.hpp"
#include "audit_turns.hpp"
#include <atomic>
#include <iostream>
#include <limits>
#include <numeric>
#include <openssl/evp.h>
#include <iomanip>
#include <sstream>

namespace {
using namespace chapters_audit;
using namespace independent;
using I=int64_t;
using W=uint64_t;
constexpr I unit=I(1)<<56;
struct Bounds {
    I l,h;
    bool operator==(const Bounds&)const=default;
    Bounds flip()const{return {-h,-l};}
};
static_assert(sizeof(Bounds)==16 && endian::native==endian::little);
I floorDiv(I x,int d){return x/d-(x%d<0);}
I ceilDiv(I x,int d){return x/d+(x%d>0);}
void readBytes(void* data,size_t n){
    require(bool(cin.read(reinterpret_cast<char*>(data),n)),"short stream");
}
void writeBytes(const void* data,size_t n){
    require(bool(cout.write(reinterpret_cast<const char*>(data),n)),"short write");
}
string hashBytes(const void* data,size_t n){
    unsigned char bytes[32];
    unsigned size=0;
    require(EVP_Digest(data,n,bytes,&size,EVP_sha256(),nullptr)&&size==32,"digest");
    ostringstream s;s<<hex<<setfill('0');
    for(auto a:bytes)s<<setw(2)<<int(a);
    return s.str();
}

struct Archive:Plan {
    vector<Men> men;
    int m,step;
    Walker walker;
    I limit;
    vector<Bounds> table,fresh;
    vector<uint8_t> flag;
    vector<int> seeds,rest;
    vector<vector<int>> waves;
    W maxSlack=0;
    Bounds* row(int k){return table.data()+size_t(k)*step;}
    const Bounds* row(int k)const{return table.data()+size_t(k)*step;}
    Bounds pay(int code)const{return code>0?fresh[code]:Bounds{-unit*code,-unit*code};}
    bool valid(Bounds v)const{return -limit<=v.l&&v.l<=v.h&&v.h<=limit;}
    explicit Archive(const Path& path):Plan(path),men(sides(n)),m(men.size()),
        step(fields+1),walker{m},limit(unit*(rate==1?1:3)),
        table(size_t(step)*m*m),fresh(step),flag(m*m),waves(50*n+1){
        vector<int> pip(m);
        vector<uint32_t> cover(m);
        vector<array<uint32_t,6>> target(m);
        for(int i=1;i<m;i++){
            auto& a=men[i];
            for(int p=1;p<=25;p++)if(a.count[p]){
                pip[i]+=p*a.count[p];
                if(p<25&&a.count[p]>=2)cover[i]|=1u<<(25-p);
                if(a.count[25]&&p!=25)continue;
                for(int d=1;d<=6;d++)
                    if(p>d||(a.far()<=6&&(p==d||a.far()==p)))
                        target[i][d-1]|=1u<<max(0,p-d);
            }
        }
        for(int i=1;i<m;i++){
            auto mask=mirror(men[i]);
            for(int j=1;j<m;j++)if(!(men[j].used&mask)){
                int id=i*m+j;
                bool anchor=men[i].count[25];
                if(!anchor&&!men[j].count[25])
                    for(auto targets:target[j])if(!(targets&~cover[i]))anchor=true;
                if(anchor){
                    seeds.push_back(id);
                    flag[id]=255;
                }else{
                    rest.push_back(id);
                    int t=pip[i]+pip[j];
                    waves[t].push_back(id);
                    flag[id]=uint8_t(t);
                }
            }
        }
        auto live=seeds.size()+rest.size();
        require(live==array<W,4>{0,601,106552,7953353}[n],"board count");
        cerr<<"live="<<live<<" seed="<<seeds.size()<<" rest="<<rest.size()
            <<" fields="<<fields<<" gridBytes="<<sizeof(Bounds)*table.size()<<endl;
    }
    void header(bool pack){
        ifstream p(dir/"plan",ios::binary);
        string src(istreambuf_iterator<char>(p),{});
        array<W,5> want={0x31464344,src.size(),seeds.size(),rest.size(),W(fields)};
        if(pack){
            writeBytes(want.data(),sizeof want);
            writeBytes(src.data(),src.size());
        }else{
            array<W,5> h;
            readBytes(h.data(),sizeof h);require(h==want,"header");
            string text(src.size(),' ');
            readBytes(text.data(),text.size());require(text==src,"plan mismatch");
        }
    }
    Bounds toss(int i)const{
        int j=laws[i].other;
        if(j==i)return {0,0};
        Men a;a.slots=n;
        for(int p=25-n;p<25;p++)a.put(p);
        Men b=a;
        I lo=0,hi=0;
        for(int d=1;d<=6;d++)for(int e=1;e<d;e++){
            auto z=walker.legal(a,b,d,e);
            Bounds x{limit,limit},y{limit,limit};
            for(int p=0;p<z.count;p++){
                auto t=row(z.ends[p]);
                x={min(x.l,t[i].l),min(x.h,t[i].h)};
                y={min(y.l,t[j].l),min(y.h,t[j].h)};
            }
            lo+=x.l-y.h;hi+=x.h-y.l;
        }
        return {floorDiv(lo,30),ceilDiv(hi,30)};
    }
    void starts(bool load){
        for(int i=1;i<=fields;i++){
            for(int g=0;g<3;g++)row(g)[laws[i].other]=pay(laws[i].win[g]).flip();
            if(!load)fresh[i]=toss(i);
        }
    }
    void load(){
        vector<Bounds> col(m*m);
        for(int i=1;i<=fields;i++){
            ifstream f(dir/("v"+to_string(i)),ios::binary);
            require(f.read((char*)col.data(),col.size()*sizeof(Bounds))&&f.peek()==EOF,"grid size");
            for(int id=0;id<m*m;id++){
                auto v=col[id];
                require(valid(v)&&(flag[id]||v==Bounds{0,0}),"grid range or padding");
                row(id)[i]=v;
            }
        }
        starts(false);
        for(int i=1;i<=fields;i++)require(toss(i)==fresh[i],"opening recomputation");
    }
    void columns(bool pack){
        if(pack)writeBytes(fresh.data()+1,sizeof(Bounds)*fields);
        else{
            readBytes(fresh.data()+1,sizeof(Bounds)*fields);
            for(int i=1;i<=fields;i++)require(valid(fresh[i]),"opening range");
            starts(true);
        }
        vector<I> saved(seeds.size());
        vector<uint16_t> w(max(seeds.size(),rest.size()));
        for(int i=1;i<=fields;i++){
            if(pack){
                for(size_t a=0;a<seeds.size();a++){
                    auto v=row(seeds[a])[i];
                    require(v.h-v.l<=65535,"seed width");
                    saved[a]=v.l;w[a]=uint16_t(v.h-v.l);
                }
                writeBytes(saved.data(),saved.size()*8);
                writeBytes(w.data(),seeds.size()*2);
            }else{
                readBytes(saved.data(),saved.size()*8);
                readBytes(w.data(),seeds.size()*2);
                for(size_t a=0;a<seeds.size();a++){
                    I l=saved[a];require(-limit<=l&&l<=limit-w[a],"anchor range");
                    row(seeds[a])[i]={l,l+w[a]};
                }
            }
            for(auto pm:{&Bounds::l,&Bounds::h}){
                if(pack){
                    for(size_t a=0;a<rest.size();a++)w[a]=uint16_t(row(rest[a])[i].*pm);
                    writeBytes(w.data(),rest.size()*2);
                }else{
                    readBytes(w.data(),rest.size()*2);
                    for(size_t a=0;a<rest.size();a++)row(rest[a])[i].*pm=w[a];
                }
            }
        }
        if(!pack)require(cin.peek()==EOF,"trailing data");
    }
    // On pack traverse both pips and same-row fields backwards. This
    // replaces each raw value with its slacks only after its last read.
    // On unpack do both traversals forwards. No within-wave dependency.
    W visit(int id,bool pack,Bounds* sum,Bounds* best){
        Men x=men[id/m],y=men[id%m];
        fill(sum,sum+step,Bounds{});
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            auto opts=walker.legal(x,y,d,e);
            for(int k=0;k<opts.count;k++){
                int u=opts.ends[k];
                if(u>=3&&!(flag[u]==255||(flag[u]&&flag[u]<flag[id])))return 65536;
                auto v=row(u);
                if(!k)copy(v+1,v+step,best+1);
                else for(int i=1;i<=fields;i++){
                    best[i].l=min(best[i].l,v[i].l);
                    best[i].h=min(best[i].h,v[i].h);
                }
            }
            int w=d==e?1:2;
            for(int i=1;i<=fields;i++){
                sum[i].l-=w*best[i].h;
                sum[i].h-=w*best[i].l;
            }
        }
        auto v=row(id);
        W big=0;
        for(int a=1;a<=fields;a++){
            int i=pack?step-a:a;
            auto& law=laws[i];
            auto s=sum[law.other];
            I l=floorDiv(s.l,36),h=ceilDiv(s.h,36);
            if(law.accept){
                auto c=v[law.accept],p=pay(law.win[0]);
                l=max(l,min(rate*c.l,p.l));h=max(h,min(rate*c.h,p.h));
            }
            // Reflection about the rounded Bellman interval converts
            // a price to two slacks and vice versa.
            auto z=v[i];
            v[i]={l-z.l,pack?z.h-h:h+z.h};
            auto slack=pack?v[i]:z;
            if(min(slack.l,slack.h)<0||max(slack.l,slack.h)>65535||(!pack&&!valid(v[i])))
                return 65536;
            big=max(big,W(max(slack.l,slack.h)));
        }
        return big;
    }
    void transform(bool pack){
        W peak=0;
        atomic<bool> bad=false;
        #pragma omp parallel reduction(max:peak)
        {
            vector<Bounds> total(step),choice(step);
            for(int p=1;p<int(waves.size());p++){
                int t=pack?int(waves.size())-p:p;
                auto& wave=waves[t];
                #pragma omp for schedule(dynamic,32)
                for(size_t k=0;k<wave.size();k++)if(!bad.load(memory_order_relaxed)){
                    auto s=visit(wave[k],pack,total.data(),choice.data());
                    if(s>=65536)bad.store(true,memory_order_relaxed);
                    peak=max(peak,s);
                }
                // Implicit barrier, including on malformed input.
            }
        }
        require(peak<65536,"bad dependency, residual or decoded price");
        maxSlack=peak;
        cerr<<"maxSlack="<<maxSlack<<endl;
    }
    void output(bool write){
        for(int i=1;i<=fields;i++)require(toss(i)==fresh[i],"opening mismatch");
        for(int k=0;k<3;k++)fill(row(k),row(k)+step,Bounds{});
        vector<Bounds> col(m*m);
        for(int i=1;i<=fields;i++){
            for(int id=0;id<m*m;id++)col[id]=row(id)[i];
            auto size=col.size()*sizeof(Bounds);
            auto name="v"+to_string(i);
            cout<<hashBytes(col.data(),size)<<"  "<<name<<"\n";
            if(write){
                auto temp=dir/(name+".part");
                ofstream f(temp,ios::binary);
                f.write((char*)col.data(),size);f.close();
                require(bool(f),"table write");
                filesystem::rename(temp,dir/name);
            }
        }
    }
};
}
int main(int argc,char**argv)try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    require(argc==3,"chapter_fold pack|check|unpack DIR");
    string mode=argv[1];
    require(mode=="pack"||mode=="check"||mode=="unpack","mode");
    Archive a(argv[2]);
    if(mode=="pack"){
        a.load();a.transform(true);a.header(true);a.columns(true);
    }else{
        a.header(false);a.columns(false);a.transform(false);a.output(mode=="unpack");
    }
    cout.flush();require(bool(cout),"stream");
}catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
