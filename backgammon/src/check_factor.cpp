// Independent proof replay for the matrix-free contact calculation.
// Generate both orders of every two-play prefix. Only doubles can require
// further steps. Cache their best continuation of length at most two.
#include "factor_men.hpp"
namespace {
using namespace factor_audit;
struct Interval{
    U l,r;
    Interval plus(U u)const{return {l+u,r+u};}
    void compare(Interval b){l=min(l,b.l);r=min(r,b.r);}
};
using Six=array<Interval,6>;
struct Check:Catalog{
    bool single;
    U scale,bias;
    unique_ptr<Interval[]> table;
    vector<Six*> cached;
    unique_ptr<Six[]> pool;
    U last=0;
    explicit Check(int count,bool one):Catalog(count),single(one),scale(1u<<(single?28:27)),
        bias((single?1:3)*scale+1){}
    U load(string path){
        ifstream f(path,ios::binary);
        array<U,16> h{};
        f.read((char*)h.data(),sizeof h);
        array<U,16> want{0x31465344,U(n),single,h[3],scale,bias,U(m),U((m+15)/16)};
        need(h==want,"header");
        vector<U> buf(m*16);
        for(int k=0;k<m;k+=16){
            f.read((char*)buf.data(),buf.size()*4);
            need(bool(f),"truncated input");
            for(int a=1;a<m;a++)for(int b=max(k,1);b<min(k+16,m);b++){
                auto value=buf[a*16+b-k];
                need(value&&value<2*bias,"value range");
                auto &entry=table[W(a)*m+b];
                (h[3]%2?entry.r:entry.l)=value;
            }
        }
        need(f.peek()==EOF,"trailing input");
        return h[3];
    }
    void open(const string &path){
        table.reset(new Interval[W(m)*m]);
        U old=load(path+".prev");last=load(path+".last");
        need(last>0&&last==old+1,"not consecutive");
        W sz=W(m-marked+omp_get_max_threads())*m;
        pool.reset(new Six[sz]);cached.resize(m);
        cout<<"grid="<<W(m)*m*sizeof(Interval)<<" suffix="<<sz*sizeof(Six)
            <<" iteration="<<last<<endl;
        for(int y=1;y<m;y++){
            const Men &opp=man[y];
            U loss=(single||opp.count[0]?1:opp.rear>=19?3:2)*scale;
            table[W(y)*m]={bias-loss,bias-loss};
            if(y>=marked)cached[y]=pool.get()+W(y-marked)*m;
        }
    }
    struct Stat{
        W live=0,fail=0,notExact=0,prefix=0,forced=0;
        U width=0;
        void append(Stat b){
            live+=b.live;fail+=b.fail;notExact+=b.notExact;
            prefix+=b.prefix;forced+=b.forced;width=max(width,b.width);
        }
    };
    Stat inspect(int y){
        if(y<marked)cached[y]=pool.get()+W(m-marked+omp_get_thread_num())*m;
        auto store=cached[y];
        Interval *db=table.get()+W(y)*m;
        store[0].fill(db[0].plus(2*cost));
        Stat s;
        for(int x=1;x<m;++x)if(!(man[x].conflict&man[y].occupied)){
            ++s.live;
            // Empty, every one-step prefix and every two-step prefix.
            // Underuse penalties exceed the entire range of an equity.
            array<Interval,15> mixed;
            mixed.fill(db[x].plus(3*cost));
            Six two,four;
            two.fill(db[x].plus(2*cost));
            four.fill({no,no});
            auto &l=moves[x];
            for(int i=0;i<l.count;i++){
                auto a=l.steps[i];
                int b=landing[y][a.touch];if(b<0)continue;
                int t=a.child,d=a.die;
                Interval stop=table[W(b)*m+t];
                two[d].compare(stop.plus(cost));
                for(int e=0;e<d;e++)mixed[key[d][e]].compare(stop.plus(cost));
                for(int e=d+1;e<6;e++)mixed[key[d][e]].compare(stop.plus(2*cost));
                auto &k=moves[t];
                for(int j=0;j<k.count;j++){
                    auto c=k.steps[j];
                    int z=landing[b][c.touch];if(z<0)continue;
                    ++s.prefix;
                    auto v=table[W(z)*m+c.child];
                    if(c.die==d){
                        two[d].compare(v);
                        four[d].compare(cached[z][c.child][d]);
                    }else mixed[key[d][c.die]].compare(v);
                }
            }
            store[x]=two;
            W low=0,high=0;
            auto include=[&](Interval u){
                low+=u.l%cost;high+=u.r%cost;
                s.forced+=u.l>=cost;
            };
            for(auto v:mixed)include(v);
            low*=2;high*=2;
            for(int d=0;d<6;d++)include(four[d].l==no?two[d]:four[d]);
            Interval v=table[W(x)*m+y];
            W lo=72ull*bias-high,hi=72ull*bias-low;
            s.fail+=v.l>v.r||36ull*v.l>lo||36ull*v.r<hi;
            s.notExact+=(last%2?v.r!=(hi+35)/36:v.l!=lo/36);
            s.width=max(s.width,v.r-v.l);
        }
        return s;
    }
    void verify(bool updateOnly){
        Stat result;
        auto start=Clock::now();
        for(int j=n;j>=0;j--){
            auto &which=bars[j];
            #pragma omp parallel
            {
                Stat partial;
                #pragma omp for schedule(dynamic,1)
                for(int i=0;i<int(which.size());i++)if(which[i])partial.append(inspect(which[i]));
                #pragma omp critical
                result.append(partial);
            }
            cout<<"bars="<<j<<" live="<<result.live<<" elapsed="
                <<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
        W expected=array<W,5>{0,601,106552,7953353,339136154}[n];
        cout<<"live="<<result.live<<" ordered="<<36*result.live<<" prefixes="<<result.prefix
            <<" underuse="<<result.forced<<" maxWidth="<<result.width<<"/"<<scale
            <<" errors="<<result.fail<<" updateErrors="<<result.notExact<<endl;
        need(result.live==expected&&result.notExact==0,"update mismatch");
        if(!updateOnly)need(result.fail==0,"invalid bounds");
        cout<<(updateOnly?"one update matches":"verified both barriers and final update")<<endl;
    }
};
}
int main(int argc,char **argv)try{
    using namespace std;
    bool single=false,update=false;
    need(argc>=3,"check_factor N base [late] [step]");
    for(int i=3;i<argc;i++){
        if(string(argv[i])=="late")single=true;
        else if(string(argv[i])=="step")update=true;
        else throw runtime_error("key");
    }
    Check check(stoi(argv[1]),single);
    check.open(argv[2]);check.verify(update);
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
