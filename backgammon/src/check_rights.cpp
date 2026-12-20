// Reconstruct every two-step prefix independently. Check the full-step
// directed update, both stationary inequalities and all overlap masks.
// Does NOT infer global uniqueness of a normalized-cube solution.
#include "factor_scan.hpp"
namespace {
using namespace factor_audit;
using Header=array<W,8>;
struct Block {W mask=0;U offset=0;};
struct Count{
    W boards=0,prefixes=0,updates=0,crossed=0,barriers=0,minimal=0;
    W checker=0,ordered=0,cube=0,response=0,offers=0,takes=0,gap=0;
    void merge(const Count& b){
        boards+=b.boards;prefixes+=b.prefixes;updates+=b.updates;
        crossed+=b.crossed;barriers+=b.barriers;minimal+=b.minimal;
        checker+=b.checker;ordered+=b.ordered;cube+=b.cube;response+=b.response;
        offers+=b.offers;takes+=b.takes;gap=max(gap,b.gap);
    }
};
template<class T>struct Inspector:Scan{
    static constexpr bool wide=sizeof(T)==8;
    W unit;
    bool plain,step;
    int stride;
    vector<Block> map;
    vector<T> value;
    vector<U> other;
    vector<uint8_t> spread;
    vector<vector<Flag>> flags;
    int right;
    W ownerStep=0;
    explicit Inspector(int n,bool late,bool naked,bool one):Scan(n,late),unit(W(1)<<(wide?56:late?28:27)),
        plain(naked),step(one),stride((m+63)/64){
        bias=(single?1:3)*unit+1;
        table.reset(new Interval[W(m)*m]);
        for(int i=0;i<3;i++){
            W z=bias-(single?1:i+1)*unit;
            table[i]={z,z};
        }
        value.resize(live);
        if(!step){
            if constexpr(wide)spread.resize(live);
            else other.resize(live);
        }
        map.resize(m*stride);
        U p=0;
        for(int x=1;x<m;++x)for(int y=1;y<m;++y)if(legal(x,y)){
            auto &q=map[x*stride+y/64];
            if(!q.mask)q.offset=p;
            q.mask|=W(1)<<(y%64);p++;
        }
        need(p==live,"live count");
    }
    inline U dense(int x,int y)const{
        const auto &q=map[x*stride+y/64];
        return q.offset+popcount(q.mask&((W(1)<<(y%64))-1));
    }
    // Source at swapped right from the old and new grids. Target at
    // current right, in row order. For a one-step check the old source
    // and new target suffice except at an offer, which needs fresh A too.
    W load(const string &file,bool before,bool onlyOwner=false){
        ifstream f(file,ios::binary);
        Header h{};
        f.read((char*)h.data(),sizeof h);
        Header want{0x31525344,W(n),single,h[3],unit,W(m),live,plain};
        need(f&&h==want,"header");
        vector<T> row(m);
        for(int r=0;r<(plain||onlyOwner?1:2);r++){
            U j=0;
            for(int x=1;x<m;x++){
                int len=0;
                for(int i=0;i<stride;i++)len+=popcount(map[x*stride+i].mask);
                f.read((char*)row.data(),size_t(len)*sizeof(T));need(bool(f),"short grid");
                int ptr=0;
                for(int y=1;y<m;y++)if(legal(x,y)){
                    W z=row[ptr++];
                    need(z>0&&z<2*bias,"value range");
                    if(plain||r!=right){
                        auto& v=table[x*m+y];
                        (h[3]%2?v.r:v.l)=z;
                        if(step&&before)v={z,z};
                    }
                    if(r==right){
                        if(!before||!step){
                            if(step||before)value[j]=z;
                            else if constexpr(wide){
                                W lo=h[3]%2?value[j]:z,hi=h[3]%2?z:value[j];
                                need(lo<=hi&&hi-lo<256,"spread outside [0,255]");
                                value[j]=lo;spread[j]=uint8_t(hi-lo);
                            }else other[j]=U(z);
                        }
                    }
                    ++j;
                }
                need(ptr==len,"rank");
            }
            need(j==live,"count");
        }
        if(onlyOwner){
            f.seekg(0,ios::end);
            need(f&&f.tellg()==streamoff(64+2*live*sizeof(T)),"owner length");
        }
        need(f.peek()==EOF,"length");
        return h[3];
    }
    W center(const string& file){
        ifstream f(file,ios::binary);
        Header h{};f.read((char*)h.data(),64);
        Header want{0x31435344,W(n),single,h[3],unit,W(m),live,W(right)};
        need(f&&h==want,"center header");
        vector<T> row(m);
        for(int x=1;x<m;x++){
            int len=0;
            for(int i=0;i<stride;i++)len+=popcount(map[x*stride+i].mask);
            f.read((char*)row.data(),len*sizeof(T));need(bool(f),"center data");
            int ptr=0;
            for(int y=1;y<m;y++)if(legal(x,y)){
                W z=row[ptr++];need(z>0&&z<2*bias,"center range");
                auto& v=table[x*m+y];
                (h[3]%2?v.r:v.l)=z;
            }
            need(ptr==len,"rank");
        }
        need(f.peek()==EOF,"center length");
        return h[3];
    }
    Interval target(int x,int y)const{
        U j=dense(x,y);W z=value[j];
        if(step)return {z,z};
        if constexpr(wide)return {z,z+spread[j]};
        else return (right>=2?ownerStep:last)%2?Interval{z,other[j]}:Interval{other[j],z};
    }
    W offer(W v)const{
        if(2*v<=bias)return 1;
        return min(unit+bias,2*v-bias);
    }
    Count audit(int y){
        Count s;
        auto db=table.get();
        s.prefixes=scan(y,[&](int x,const auto& mixed,const Six& two,const Six& four){
            s.boards++;
            W low=0,high=0;U bits=0;
            auto include=[&](Choice c,int d,int e){
                auto v=db[c.best&indexMask];
                if(c.rival!=no){
                    W other=db[c.rival&indexMask].l;
                    if(other<v.r){
                        bits|=1u<<bit[d][e];s.checker++;s.ordered+=1+(d!=e);
                    }
                    v.l=min(v.l,other);
                }
                low+=v.l;high+=v.r;
            };
            for(int d=0;d<6;++d)for(int e=0;e<d;++e)include(mixed[key[d][e]],d,e);
            low*=2;high*=2;
            for(int d=0;d<6;d++)include(four[d].best==no?two[d]:four[d],d,d);
            W lo=72*bias-high,hi=72*bias-low;
            if(right){
                auto a=right>=2?target(x,y):db[x*m+y];
                if(right>=2)need(a.l<=a.r,"owner crossed");
                W floor=36*offer(a.l),ceil=36*offer(a.r);
                if(!step){
                    if(2*a.r<=2*bias+unit)s.takes++;
                    else if(2*a.l<2*bias+unit){bits|=1u<<22;s.response++;}
                    if(lo<ceil){
                        if(2*a.l>bias&&floor>=hi)s.offers++;
                        else{bits|=1u<<21;s.cube++;}
                    }
                }
                lo=max(lo,floor);hi=max(hi,ceil);
            }
            auto v=right>=2?db[x*m+y]:target(x,y);
            s.updates+=last%2?v.r!=(hi+35)/36:v.l!=lo/36;
            if(!step){
                s.crossed+=v.l>v.r;
                s.barriers+=36*v.l>lo||36*v.r<hi;
                s.gap=max(s.gap,v.r-v.l);
                s.minimal+=v.l==v.r;
                if(bits&&!flags.empty())flags[y].push_back({U(x*m+y),bits});
            }
        });
        return s;
    }
    void run(const string &path,int r,const string &dest,const string& owner=""){
        auto start=Clock::now();
        W k;
        if(r>=2){
            right=0;
            W u=load(owner+".prev",true,true);
            ownerStep=load(owner+".last",false,true);
            need(ownerStep>0&&ownerStep==u+1&&ownerStep%2==0,"owner parity");
            right=r;
            if(r==3)for(int i=0;i<3;i++)table[i]={bias-unit,bias-unit};
            k=center(path+".prev");last=center(path+".last");
            cout<<"ownerStep="<<ownerStep<<endl;
        }else{
            right=r;
            k=load(path+".prev",true);last=load(path+".last",false);
        }
        need(last&&last==k+1,"nonconsecutive");
        if(!pool)prepare();
        if(!dest.empty())flags.assign(m,{});
        Count t;
        for(int j=n;j>=0;--j){
            auto &which=bars[j];
            #pragma omp parallel
            {
                Count partial;
                #pragma omp for schedule(dynamic,1)
                for(int i=0;i<int(which.size());i++)if(which[i])partial.merge(audit(which[i]));
                #pragma omp critical
                t.merge(partial);
            }
            cout<<"bars="<<j<<" live="<<t.boards<<" elapsed="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
        }
        cout<<"right="<<r<<" plain="<<plain<<" stepOnly="<<step<<" k="<<last
            <<" live="<<t.boards<<" ordered="<<36*t.boards<<" prefixes="<<t.prefixes
            <<" updateErrors="<<t.updates;
        if(!step)cout<<" crossed="<<t.crossed<<" barrierErrors="<<t.barriers
            <<" width="<<t.gap<<"/"<<unit<<" zeroWidth="<<t.minimal
            <<" overlaps="<<t.checker<<" orderedOverlaps="<<t.ordered
            <<" offerUnsettled="<<t.cube<<" answerUnsettled="<<t.response
            <<" offers="<<t.offers<<" takes="<<t.takes;
        cout<<endl;
        need(t.boards==live&&t.updates==0&&t.crossed==0&&t.barriers==0,"replay mismatch");
        if(!dest.empty()){
            ofstream file(dest+"."+to_string(r),ios::binary);
            for(auto& a:flags)if(!a.empty())file.write((const char*)a.data(),a.size()*sizeof(Flag));
            file.close();need(bool(file),"flags");
        }
    }
};
}
int main(int argc,char** argv)try{
    need(argc>=3,"check_rights N base [late] [wide] [plain] [step] [flags=FILE] [right=0|1] [owner=BASE [jacoby]]");
    int n=stoi(argv[1]),which=-1;
    string base=argv[2],flags,owner;
    bool late=false,wide=false,plain=false,step=false,jac=false;
    for(int i=3;i<argc;i++){
        string t=argv[i];
        if(t=="late")late=true;
        else if(t=="wide")wide=true;
        else if(t=="plain")plain=true;
        else if(t=="step")step=true;
        else if(t=="jacoby")jac=true;
        else if(t.starts_with("owner="))owner=t.substr(6);
        else if(t.starts_with("flags="))flags=t.substr(6);
        else if(t=="right=0"||t=="right=1")which=t.back()-'0';
        else throw runtime_error("option");
    }
    need((!step||flags.empty())&&(!plain||which!=1),"incompatible options");
    need(owner.empty()?!jac:(!plain&&!step&&which<0),"center options");
    auto go=[&]<class T>(){
        Inspector<T> z(n,late,plain,step);
        if(!owner.empty()){z.run(base,jac?3:2,flags,owner);return;}
        for(int i=0;i<(plain?1:2);i++)if(which<0||which==i)z.run(base,i,flags);
    };
    if(wide)go.template operator()<W>();else go.template operator()<U>();
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
