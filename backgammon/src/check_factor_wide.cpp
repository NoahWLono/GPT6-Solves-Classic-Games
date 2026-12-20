// Validate both barriers, reproduce the last update exactly, and
// determine every decision needing a separate proof for an exact policy.
#include "factor_proof.hpp"
#include "factor_scan.hpp"
namespace {
using namespace factor_audit;
struct Stat{
    W live=0,fail=0,notExact=0,prefix=0,affected=0,overlap=0,orderedOverlap=0,width=0;
    void append(Stat b){
        live+=b.live;fail+=b.fail;notExact+=b.notExact;prefix+=b.prefix;
        affected+=b.affected;overlap+=b.overlap;orderedOverlap+=b.orderedOverlap;
        width=max(width,b.width);
    }
};
struct Audit:Scan{
    using Scan::Scan;
    vector<vector<Flag>> flags;
    void prepare(bool collect){
        Scan::prepare();
        if(collect)flags.resize(m);
    }
    Stat inspect(int y){
        Stat s;
        auto db=table.get();
        s.prefix=scan(y,[&](int x,const auto& mixed,const Six& two,const Six& four){
            ++s.live;
            W low=0,high=0;U ambiguous=0;
            auto include=[&](Choice c,int d,int e){
                Interval v=db[c.best&indexMask];
                if(c.rival!=no){
                    W other=db[c.rival&indexMask].l;
                    if(other<v.r){
                        ambiguous|=1u<<bit[d][e];s.overlap++;s.orderedOverlap+=1+(d!=e);
                    }
                    v.l=min(v.l,other);
                }
                low+=v.l;high+=v.r;
            };
            for(int d=0;d<6;++d)for(int e=0;e<d;++e)include(mixed[key[d][e]],d,e);
            low*=2;high*=2;
            for(int d=0;d<6;d++)include(four[d].best==no?two[d]:four[d],d,d);
            U id=x*m+y;
            if(ambiguous){
                ++s.affected;
                if(!flags.empty())flags[y].push_back({id,ambiguous});
            }
            Interval v=db[id];
            W lo=72*bias-high,hi=72*bias-low;
            s.fail+=v.l>v.r||36*v.l>lo||36*v.r<hi;
            s.notExact+=(last%2?v.r!=(hi+35)/36:v.l!=lo/36);
            s.width=max(s.width,v.r-v.l);
        });
        return s;
    }
    void verify(const string &path){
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
            cout<<"bars="<<j<<" live="<<result.live<<" overlaps="<<result.overlap<<" elapsed="
                <<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
        cout<<"live="<<result.live<<" ordered="<<36*result.live<<" prefixes="<<result.prefix
            <<" maxWidth="<<result.width<<"/"<<scale<<" affected="<<result.affected
            <<" overlap="<<result.overlap<<" orderedOverlap="<<result.orderedOverlap
            <<" errors="<<result.fail<<" updateErrors="<<result.notExact<<endl;
        need(result.live==live&&result.notExact==0&&result.fail==0,"replay mismatch");
        if(!path.empty()){
            ofstream f(path,ios::binary);
            for(auto &row:flags)if(!row.empty())f.write((const char*)row.data(),sizeof(Flag)*row.size());
            f.close();need(bool(f),"flags");
        }
        cout<<"verified both barriers and final update"<<endl;
    }
};
}
int main(int argc,char **argv)try{
    using namespace std;
    bool single=false;
    string flags,proof;
    need(argc>=3,"check_factor_wide N base [late] [flags=FILE] [proof=FILE]");
    for(int i=3;i<argc;i++){
        string cmd=argv[i];
        if(cmd=="late")single=true;
        else if(cmd.starts_with("flags="))flags=cmd.substr(6);
        else if(cmd.starts_with("proof="))proof=cmd.substr(6);
        else throw runtime_error("key");
    }
    Audit check(stoi(argv[1]),single);
    check.open(argv[2]);check.prepare(!flags.empty()||!proof.empty());check.verify(flags);
    if(!proof.empty()){
        check.pool.reset();
        factor_audit::Precision p(check);p.read(proof);p.verify(check.flags);
    }
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
