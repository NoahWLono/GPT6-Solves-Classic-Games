// Independent sparse proof of exact decisions from the two wide DSR1
// endpoints. Every claimed point is derived from earlier points and
// the enclosing table. No approximate midpoint enters a comparison.
#include "factor_proof.hpp"
#include <map>
#include <set>
namespace {
using namespace factor_audit;
using I=int64_t;
using Z=__int128_t;
using Header=array<W,8>;
constexpr Z S=Z(scale)*den;
struct Box{
    Z l,r;
    bool point()const{return l==r;}
};
struct Block{W mask=0;U offset=0;};
struct Lane{
    vector<I> low;
    vector<uint16_t> width;
};
string decimal(Z x){
    if(x<0)return "-"+decimal(-x);
    if(!x)return "0";
    string s;
    while(x){s.push_back('0'+x%10);x/=10;}
    reverse(s.begin(),s.end());return s;
}
inline Box doubled(Box a){return {min(S,2*a.l),min(S,2*a.r)};}
inline Box better(Box a,Box b){return {max(a.l,b.l),max(a.r,b.r)};}
inline U keyOf(U id,int r){return 4*id+r;}
inline int switchRight(int r){return r<2?1-r:r;}
struct Database:Prices{
    int stride;
    vector<Block> mapRows;
    Lane prices[4];
    W clipped=0;
    explicit Database(int n,bool late):Prices(n,late),stride((m+63)/64),mapRows(m*stride){
        need(4*W(m)*m<UINT32_MAX,"key overflow");
        U offset=0;
        for(int x=1;x<m;x++)for(int y=1;y<m;y++)if(legal(x,y)){
            auto& q=mapRows[x*stride+y/64];if(!q.mask)q.offset=offset;
            q.mask|=W(1)<<(y%64);offset++;
        }
        need(offset==live,"rank count");
    }
    U rank(U id)const{
        U x=id/m,y=id%m;
        auto& q=mapRows[x*stride+y/64];
        return q.offset+popcount(q.mask&((W(1)<<(y%64))-1));
    }
    void loadLane(ifstream& lo,ifstream& hi,int r,W offset){
        auto& a=prices[r];
        a.low.resize(live);a.width.resize(live);
        vector<W> l(m),u(m);
        U j=0;
        for(int x=1;x<m;x++){
            int len=0;
            for(int b=0;b<stride;b++)len+=popcount(mapRows[x*stride+b].mask);
            lo.read((char*)l.data(),8*len);hi.read((char*)u.data(),8*len);
            need(lo&&hi,"truncated lane");
            int p=0;
            for(int y=1;y<m;y++)if(legal(x,y)){
                W k=l[p],t=u[p];p++;
                need(k&&k<=t&&t<2*offset&&t-k<=65535,"price range");
                I first=I(k)-I(offset),last=I(t)-I(offset);
                // If either side is off the corresponding single bound is
                // invariant. It is safe to intersect before searching.
                if(single||r==3||man[x].count[0])first=max(first,-I(scale));
                if(single||r==3||man[y].count[0])last=min(last,I(scale));
                need(first<=last,"inconsistent clip");
                clipped+=(last-first!=I(t-k));
                a.low[j]=first;a.width[j]=uint16_t(last-first);j++;
            }
            need(p==len,"length rank");
        }
        need(j==live,"live lane");
    }
    void openPair(const string& path){
        ifstream l(path+".last",ios::binary),u(path+".prev",ios::binary);
        Header low{},high{};l.read((char*)low.data(),64);u.read((char*)high.data(),64);
        W k=low[3];Header target{0x31525344,W(n),single,k,scale,W(m),live,0};
        need(l&&k&&k%2==0&&low==target,"lower grid");
        target[3]--;need(u&&high==target,"upper grid");
        for(int i=0;i<2;i++)loadLane(l,u,i,bias);
        need(l.peek()==EOF&&u.peek()==EOF,"excess bytes");
        cout<<"population="<<n<<" late="<<single<<" cutoff="<<k<<" live="<<live
            <<" clipped="<<clipped<<endl;
    }
    void openCenter(const string& path,int r){
        ifstream l(path+".last",ios::binary),u(path+".prev",ios::binary);
        Header low{},high{};l.read((char*)low.data(),64);u.read((char*)high.data(),64);
        W k=low[3];Header target{0x31435344,W(n),single,k,scale,W(m),live,W(r)};
        need(l&&k&&k%2==0&&low==target,"lower center");
        target[3]--;need(u&&high==target,"upper center");
        loadLane(l,u,r,bias);
        need(l.peek()==EOF&&u.peek()==EOF,"excess center bytes");
        cout<<"center="<<r<<" step="<<k<<" totalClipped="<<clipped<<endl;
    }
    bool valid(U b)const{
        U a=b/4;
        return a>=U(m)&&a<U(m*m)&&a%m&&legal(a/m,a%m)&&!prices[b%4].low.empty();
    }
    Box raw(U k)const{
        U i=k/4,r=k%4;
        if(i<3){Z a=-S*(single||r==3?1:i+1);return {a,a};}
        U j=rank(i);
        Z l=Z(prices[r].low[j])*den;
        return {l,l+Z(prices[r].width[j])*den};
    }
};
struct End{
    U id;
    Box value;
};
struct Form{
    Z constant=0;
    map<U,int> coeff;
    bool operator==(const Form&)const=default;
};
struct Exact:Database{
    unordered_map<U,Z> points;
    vector<U> order;
    vector<uint8_t> mark;
    W deep=0,failed=0,visiting=0,offGrid=0;
    explicit Exact(int n,bool late):Database(n,late){}
    Box price(U k)const{
        auto b=raw(k);if(b.point())return b;
        auto z=points.find(k);
        if(z!=points.end())return {z->second,z->second};
        return b;
    }
    // Use the corrected upper first, then the clipped upper and key.
    End pick(const Suffixes& m,int r)const{
        U i=keyOf(m.ids[0],r);
        Box b=price(i);
        for(int j=1;j<m.count;j++){
            U k=keyOf(m.ids[j],r);if(k==i)continue;
            auto v=price(k);
            if(v.r<b.r||(v.r==b.r&&pair(raw(k).r,k)<pair(raw(i).r,i))){i=k;b=v;}
        }
        return {i,b};
    }
    Box all(const Suffixes& m,int r)const{
        auto b=price(keyOf(m.ids[0],r));
        for(int j=1;j<m.count;j++){
            auto v=price(keyOf(m.ids[j],r));
            b.l=min(b.l,v.l);b.r=min(b.r,v.r);
        }
        return b;
    }
    Box roll36(U k)const{
        Suffixes moves(*this);int r=switchRight(k%4);Box sum{};
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
            moves.roll(k/4,d,e);
            Box v=all(moves,r);
            sum.l-=(1+(d!=e))*v.r;sum.r-=(1+(d!=e))*v.l;
        }
        return sum;
    }
    Box cube36(U k)const{
        auto v=doubled(price(k/4*4));
        return {36*v.l,36*v.r};
    }
    // This function is the entire point inference rule. Read-only, no
    // traversal shortcuts or memoized assumptions on pending points.
    void insert(U k,Z z){
        auto b=raw(k);
        need(!b.point()&&b.l<=z&&z<=b.r,"point range");
        auto v=roll36(k);
        if(k%4)v=better(v,cube36(k));
        need(v.point()&&v.l==36*z,"point derivation");
        need(points.emplace(k,z).second,"repeated point");order.push_back(k);
    }
    void readProof(const string& path){
        ifstream f(path);
        need(bool(f),"proof file");
        while(f>>ws&&f.peek()!=EOF){
            W k;string text;
            need(bool(f>>k>>text)&&k<UINT32_MAX&&valid(U(k)),"proof key");
            auto a=raw(k);auto z=read_big(text);
            need(z<=Big(a.r-a.l),"offset");
            insert(k,a.l+Z(z));
        }
        need(f.eof(),"proof input");
        cout<<"replayedPoints="<<points.size()<<endl;
    }
    void saveProof(const string& path)const{
        ofstream f(path);
        for(U k:order)f<<k<<' '<<decimal(points.at(k)-raw(k).l)<<'\n';
        f.close();need(bool(f),"proof output");
        cout<<"derived="<<order.size()<<" maxDepth="<<deep<<" notPoint="<<failed
            <<" cycles="<<visiting<<" offGrid="<<offGrid<<endl;
    }
    // Candidate generation. A failed search cannot make a proof valid.
    bool narrow(U k,int depth=0){
        Box cur=price(k);if(cur.point())return true;
        if(depth>32)return false;
        if(mark.empty())mark.resize(4*W(m)*m);
        auto& state=mark[k];
        if(state){visiting+=state==1;return false;}
        deep=max(deep,W(depth));state=1;
        auto fail=[&](){failed++;state=2;return false;};
        auto success=[&](Z z){insert(k,z);state=3;return true;};
        if(k%4){
            auto a=cube36(k);auto b=roll36(k);
            if(a.l>=b.r){
                if(!a.point())narrow(k/4*4,depth+1);
                a=cube36(k);
                if(a.point())return success(a.l/36);
                return fail();
            }
        }
        Suffixes moves(*this);
        int r=switchRight(k%4);Z total=0;
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
            moves.roll(k/4,d,e);
            auto [id,v]=pick(moves,r);
            if(!v.point()&&!narrow(id,depth+1))return fail();
            Z low=price(id).l;
            for(int j=0;j<moves.count;j++){
                U other=keyOf(moves.ids[j],r);
                if(other==id||price(other).l>=low)continue;
                if(!narrow(other,depth+1))return fail();
                low=min(low,price(other).l);
            }
            total-=(1+(d!=e))*low;
        }
        if(k%4){
            Box a=cube36(k);
            if(a.r>total&&!a.point())narrow(k/4*4,depth+1);
            a=cube36(k);
            if(a.r>total&&!a.point())return fail();
            total=max(total,a.l);
        }
        if(total%36){offGrid++;return fail();}
        return success(total/36);
    }
    void generate(const Suffixes& choices,int r){
        auto t=pick(choices,r);
        for(int i=0;i<choices.count;i++){
            U k=keyOf(choices.ids[i],r);
            if(k==t.id||price(k).l>=t.value.r)continue;
            narrow(t.id);narrow(k);
        }
    }
    void generateCube(U k,U mask){
        narrow(k/4*4);
        if(mask&(1u<<21)){
            Suffixes moves(*this);
            for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
                moves.roll(k/4,d,e);
                int r=switchRight(k%4);
                narrow(pick(moves,r).id);generate(moves,r);
            }
        }
    }
    // Exact affine identity at the actual continuation, in units 36*S.
    bool form(U k,Form& f)const{
        auto b=price(k);
        if(b.point()){f.constant=36*b.l;return true;}
        if(k%4){
            Box a=cube36(k),b=roll36(k);
            if(a.l>=b.r){
                if(a.point()){f.constant=a.l;return true;}
                if(a.r<36*S||2*price(k/4*4).r<=S){f.coeff[k/4*4]=72;return true;}
                return false;
            }
            if(a.r>b.l)return false;
        }
        Suffixes moves(*this);int r=switchRight(k%4);
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
            moves.roll(k/4,d,e);
            auto [i,v]=pick(moves,r);
            for(int j=0;j<moves.count;j++){
                U z=keyOf(moves.ids[j],r);
                if(i!=z&&price(z).l<v.r)return false;
            }
            if(v.point())f.constant-=(1+(d!=e))*v.l;
            else f.coeff[i]-=1+(d!=e);
        }
        return true;
    }
    template<class F>void scan(const string& root,int r,F op)const{
        ifstream f(root+"."+to_string(r),ios::binary);need(bool(f),"flag file");
        Flag t;U last=0;
        while(f.peek()!=EOF){
            need(bool(f.read((char*)&t,sizeof t))&&valid(keyOf(t.at,r))&&t.at<U(m*m)
                &&t.mask&&t.mask<(1u<<(r?23:21)),"flag record");
            U rank=t.at%m*m+t.at/m;
            need(rank>last,"flag order");last=rank;
            op(t);
        }
        need(f.eof(),"flag input");
    }
    void build(const string& root,int first,int end){
        Suffixes moves(*this);
        for(int r=first;r<end;r++)scan(root,r,[&](Flag t){
            U mask=1;
            for(int d=0;d<6;d++)for(int e=0;e<=d;e++,mask*=2)if(t.mask&mask){
                moves.roll(t.at,d,e);generate(moves,switchRight(r));
            }
            if(t.mask>>21)generateCube(keyOf(t.at,r),t.mask);
        });
    }
    void prove(const string& root,int first,int end)const{
        Suffixes moves(*this);
        W issues=0;set<pair<U,U>> pending;
        for(int r=first;r<end;r++){
            W rolls=0,changed=0,cube=0,answer=0,offers=0,takes=0;
            scan(root,r,[&](Flag t){
                U mask=1;
                for(int d=0;d<6;d++)for(int e=0;e<=d;e++,mask*=2)if(t.mask&mask){
                    moves.roll(t.at,d,e);rolls++;
                    int b=switchRight(r);
                    auto [opt,v]=pick(moves,b);
                    U rawBest=opt;
                    for(int j=0;j<moves.count;j++){
                        U id=keyOf(moves.ids[j],b);
                        if(pair(raw(id).r,id)<pair(raw(rawBest).r,rawBest))rawBest=id;
                        if(id!=opt&&price(id).l<v.r)pending.emplace(min(id,opt),max(id,opt));
                    }
                    changed+=rawBest!=opt;
                }
                U k=keyOf(t.at,r);
                if(t.mask&(1u<<21)){
                    cube++;
                    Box a=roll36(k),b=cube36(k);
                    if(a.l<b.r){
                        if(a.r<=b.l)offers++;
                        else{
                            if(issues<12)cerr<<"unsettled offer key="<<k<<endl;
                            issues++;
                        }
                    }
                }
                if(t.mask&(1u<<22)){
                    answer++;auto x=price(k/4*4);
                    if(2*x.r<=S)takes++;
                    else if(2*x.l<S){
                        if(issues<12)cerr<<"unsettled response key="<<k<<endl;
                        issues++;
                    }
                }
            });
            cout<<"right="<<r<<" overlaps="<<rolls<<" changed="<<changed<<" offerFlags="<<cube
                <<" additionalOffers="<<offers<<" replyFlags="<<answer<<" additionalTakes="<<takes<<endl;
        }
        W same=0;
        for(auto [a,b]:pending){
            Form left,right;
            if(form(a,left)&&form(b,right)&&left==right){same++;continue;}
            if(issues<16)cerr<<"unsettled keys="<<a<<","<<b<<endl;
            issues++;
        }
        cout<<"distinctPairs="<<pending.size()<<" affine="<<same<<" unsettled="<<issues<<endl;
        need(!issues,"unresolved decisions");
    }
};
}
int main(int argc,char** argv)try{
    need(argc>=6,"right_proof N base flags make|verify points [late] [center=BASE [jacoby]]");
    string center;
    bool late=false,jac=false;
    for(int i=6;i<argc;i++){
        string s=argv[i];
        if(s=="late")late=true;
        else if(s=="jacoby")jac=true;
        else if(s.starts_with("center="))center=s.substr(7);
        else throw runtime_error("unknown option");
    }
    need(!jac||!center.empty(),"jacoby needs center");
    Exact t(stoi(argv[1]),late);
    t.openPair(argv[2]);
    int first=0,end=2;
    if(!center.empty()){
        first=jac?3:2;end=first+1;
        t.openCenter(center,first);
    }
    string mode=argv[4];
    if(mode=="make"){t.build(argv[3],first,end);t.saveProof(argv[5]);}
    else{need(mode=="verify","mode");t.readProof(argv[5]);}
    t.prove(argv[3],first,end);
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
