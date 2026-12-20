// Independent stake check. Two packed scores in each prefix are ordinary
// integer minima, no tiles, rounded expectations or solver topology.
#include "factor_prices.hpp"
namespace {
using namespace factor_audit;
using I=int64_t;
using Header=array<W,8>;
struct Dual{
    U a=no,b=no;
    Dual add(U x)const{return {a+x,b+x};}
    void mix(Dual v){a=min(a,v.a);b=min(b,v.b);}
};
using Six=array<Dual,6>;
struct Entry{
    Dual p;
    uint16_t ha,hb;
};
static_assert(sizeof(Entry)==12&&sizeof(Six)==48);
struct Stat{
    W live=0,has=0,prefixes=0,fail=0;
    I slackA=INT64_MAX,slackB=INT64_MAX,slackTake=INT64_MAX;
    void merge(Stat t){
        live+=t.live;has+=t.has;prefixes+=t.prefixes;fail+=t.fail;
        slackA=min(slackA,t.slackA);slackB=min(slackB,t.slackB);
        slackTake=min(slackTake,t.slackTake);
    }
};
struct Audit:Prices{
    static constexpr U margin=512,width=256,extra=1u<<26;
    U unit,H;
    W peak=0,spread=0;
    unique_ptr<Entry[]> cells;
    unique_ptr<Six[]> pool;
    vector<Six*> suffix;
    Audit(int n,bool late):Prices(n,late),
        unit(1u<<(late?28:27)),H(unit/8192),suffix(m){
        bias=(late?1:3)*unit+1;
        W count=W(m)*m,slots=W(m-marked+omp_get_max_threads())*m;
        cout<<"grid="<<count*sizeof(Entry)<<" cache="<<slots*sizeof(Six)<<" unit="<<unit<<endl;
        cells.reset(new Entry[count]);
        pool.reset(new Six[slots]);
        for(int j=marked;j<m;j++)suffix[j]=pool.get()+W(j-marked)*m;
        for(int j=0;j<3;j++){
            U z=U(bias)+extra-(single?1:j+1)*unit;
            cells[j]={{z,z},0,0};
        }
    }
    void load(const string& base,const string& file){
        ifstream low(base+".last",ios::binary),high(base+".prev",ios::binary),h(file,ios::binary);
        Header a{},b{},c{};
        low.read((char*)a.data(),64);high.read((char*)b.data(),64);h.read((char*)c.data(),64);
        last=a[3];
        Header want{0x31525344,W(n),single,last,unit,W(m),live,0};
        need(low&&last&&!(last%2)&&a==want,"lower header");want[3]--;
        need(high&&b==want,"upper header");
        want[0]=0x31485344;want[3]++;want[7]=c[7];
        need(h&&c==want&&c[7]&&c[7]<=1024,"weight header");
        vector<U> l(m),u(m);vector<uint16_t> t(m);
        for(int r=0;r<2;r++){
            W count=0;
            for(int x=1;x<m;x++){
                int len=0;
                for(int y=1;y<m;y++)len+=legal(x,y);
                low.read((char*)l.data(),len*4);high.read((char*)u.data(),len*4);
                h.read((char*)t.data(),len*2);need(low&&high&&h,"truncated input");
                int k=0;
                for(int y=1;y<m;y++)if(legal(x,y)){
                    need(l[k]&&l[k]<=u[k]&&u[k]<2*bias&&u[k]-l[k]<=width,"interval");
                    need(0<t[k]&&t[k]<=c[7],"weight range");
                    peak=max<W>(peak,t[k]);spread=max<W>(spread,u[k]-l[k]);
                    auto& z=cells[x*m+y];
                    (r?z.hb:z.ha)=t[k];
                    U p=l[k]+extra-H*t[k];need(0<p&&p<cost,"packed price");
                    (r?z.p.b:z.p.a)=p;
                    k++;
                }
                count+=k;
            }
            need(count==live,"coverage");
        }
        need(low.peek()==EOF&&high.peek()==EOF&&h.peek()==EOF,"length");
        need(peak==c[7],"peak");
    }
    Stat inspect(int y){
        Stat s;
        if(y<marked)suffix[y]=pool.get()+W(m-marked+omp_get_thread_num())*m;
        Six* out=suffix[y];
        out[0].fill(cells[end(y)].p.add(2*cost));
        for(int x=1;x<m;x++)if(legal(x,y)){
            ++s.live;
            Dual stalled=cells[y*m+x].p;
            array<Dual,15> mixed;mixed.fill(stalled.add(3*cost));
            Six twice,four{};twice.fill(stalled.add(2*cost));
            auto& options=moves[x];
            for(int i=0;i<options.count;i++){
                auto step=options.steps[i];
                int b=landing[y][step.touch];if(b<0)continue;
                int t=step.child,d=step.die;
                Dual one=cells[child(t,b)].p;
                twice[d].mix(one.add(cost));
                for(int e=0;e<d;e++)mixed[key[d][e]].mix(one.add(cost));
                for(int e=d+1;e<6;e++)mixed[key[d][e]].mix(one.add(2*cost));
                auto& rest=moves[t];
                for(int j=0;j<rest.count;j++){
                    auto next=rest.steps[j];
                    int z=landing[b][next.touch];if(z<0)continue;
                    ++s.prefixes;
                    auto v=cells[child(next.child,z)].p;
                    if(d==next.die){
                        twice[d].mix(v);four[d].mix(suffix[z][next.child][d]);
                    }else mixed[key[d][next.die]].mix(v);
                }
            }
            out[x]=twice;
            I offset=I(bias)+extra;
            I aRoll=0,bRoll=0;
            auto pay=[&](Dual p){
                aRoll+=offset-I(p.b&(cost-1));
                bRoll+=offset-I(p.a&(cost-1));
            };
            for(auto v:mixed)pay(v);
            aRoll*=2;bRoll*=2;
            for(int i=0;i<6;i++)pay(four[i].a==no?twice[i]:four[i]);
            const auto& v=cells[x*m+y];
            I a=v.p.a-offset+I(H)*v.ha,b=v.p.b-offset+I(H)*v.hb;
            I da=36*(a+I(H)*(v.ha-1)-margin)-aRoll;
            I db=36*(b+I(H)*(v.hb-1)-2*margin-width)-bRoll;
            bool take=2*a<=I(unit)+margin&&2*(a+width)+margin>=b;
            I dt=I(v.hb)-1-2*(I(v.ha)-1);
            if(take){s.has++;s.slackTake=min(s.slackTake,dt);}
            s.slackA=min(s.slackA,da);s.slackB=min(s.slackB,db);
            s.fail+=(da<0||db<0||(take&&dt<0));
        }
        return s;
    }
    void run(const string& base,const string& file){
        auto start=Clock::now();
        load(base,file);
        Stat s;
        for(int i=n;i>=0;i--){
            auto& ids=bars[i];
            #pragma omp parallel
            {
                Stat local;
                #pragma omp for schedule(dynamic,1)
                for(int j=0;j<int(ids.size());j++)if(ids[j])local.merge(inspect(ids[j]));
                #pragma omp critical
                s.merge(local);
            }
            cout<<"bars="<<i<<" live="<<s.live<<" elapsed="
                <<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
        cout<<"cutoff="<<last<<" boards="<<s.live<<" prefixes="<<s.prefixes
            <<" spread="<<spread<<" margin="<<margin<<" peak="<<peak
            <<" potentialTakes="<<s.has<<" excess="<<s.slackA<<","<<s.slackB
            <<","<<s.slackTake<<" errors="<<s.fail<<endl;
        need(!s.fail&&s.live==live,"drift failure");
    }
};
}
int main(int argc,char** argv)try{
    need(argc==4||(argc==5&&string(argv[4])=="late"),"check_drift N base weights [late]");
    Audit(stoi(argv[1]),argc==5).run(argv[2],argv[3]);
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
