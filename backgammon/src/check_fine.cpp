// Independent checker for exact selections in normalized cubeful money play.
// No forward graph, action lists or tie relations are read from the producer.
// First check an invariant box, then use it to prove the policy. A residual
// state equality must follow from independent affine expansions in that box.
#include "audit_turns.hpp"
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using namespace independent;
using I=int64_t;
using W=__int128_t;
constexpr I M=I(1)<<56;
constexpr I D=3656158440062976LL;
constexpr W scale=W(D)*M;
constexpr W pass=36*scale;
using Data=array<I,8>;
static_assert(endian::native==endian::little && sizeof(Data)==64);
void require(bool ok,string message){if(!ok)throw runtime_error(message);}
int other(int r){return r<2?1-r:r;}
struct Form {
    // constant + sum of integer multiples of unknowns, in 36 * scale units
    W constant=0;
    map<int,int> terms;
    bool operator==(const Form&) const = default;
};
struct Stats {
    int live=0;
    I overlaps=0,offers=0,takes=0,badBox=0,badOffer=0,badTake=0;
    I maxWidth=0;
    vector<pair<int,int>> unresolved;
};
struct Cert:Walker{
    vector<Men> all;
    vector<Data> x;
    vector<I> correction;
    int refined=0;
    Cert(int n,const char* path,const char* sparse,bool single):Walker{0},all(sides(n)){
        m=int(all.size());x.resize(m*m);correction.resize(4*m*m,-1);
        ifstream f(path,ios::binary);
        require(bool(f.read((char*)x.data(),x.size()*64)) && f.peek()==EOF,"size");
        for(int j=0;j<3;j++)for(int k=0;k<8;k++)
            require(x[j][k]==-M*(single||k>=6?1:j+1),"scoring");
        for(int i=0;i<m*m;i++)for(int k=0;k<8;k+=2){
            auto &r=x[i];
            require(-3*M<=r[k] && r[k]<=r[k+1] && r[k+1]<=3*M,"range");
            if(!i || i<m || i%m==0)continue;
            if(single||k==6||all[i/m].count[0]) r[k]=max(r[k],-M);
            if(single||k==6||all[i%m].count[0]) r[k+1]=min(r[k+1],M);
            require(r[k]<=r[k+1],"clip");
        }
        int last=-1;
        ifstream in(sparse);
        require(bool(in),"missing offsets");
        while(in>>ws && in.peek()!=EOF){
            int k;I c;
            require(bool(in>>k>>c) && last<k && k<4*m*m,"ids");
            int a=k/4/m,b=k/4%m;
            require(a&&b&&!(all[a].used&mirror(all[b])),"unreachable offset");
            require(c>=0 && W(c)<=W(hi(k)-lo(k))*D,"offset");
            correction[k]=c;
            last=k;refined++;
        }
        require(in.eof(),"offset stream");
    }
    I lo(int i)const{return x[i/4][2*(i%4)];}
    I hi(int i)const{return x[i/4][2*(i%4)+1];}
    W lower(int i)const{return D*W(lo(i))+max<I>(0,correction[i]);}
    W upper(int i)const{return correction[i]<0?D*W(hi(i)):lower(i);}
    // The tie break uses upper bounds before applying sparse corrections.
    int choose(const Turns& t,int column)const{
        int best=4*t.ends[0]+column;
        for(int j=1;j<t.count;j++){
            int q=4*t.ends[j]+column;
            if(pair(hi(q),q)<pair(hi(best),best))best=q;
        }
        return best;
    }
    void inspect(int s,Stats& z)const{
        Men a=all[s/m],b=all[s%m];
        W l[4]{},u[4]{};
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            auto t=legal(a,b,d,e);
            int w=1+(d!=e);
            for(int r=0;r<4;r++){
                int k=other(r);
                int opt=choose(t,k);
                W a0=lower(opt),b0=upper(opt);
                bool tight=false;
                for(int j=0;j<t.count;j++){
                    int q=4*t.ends[j]+k;
                    if(q==opt||lo(q)>=hi(opt))continue;
                    tight=true;
                    a0=min(a0,lower(q));
                    b0=min(b0,upper(q));
                    if(lower(q)<upper(opt))
                        z.unresolved.emplace_back(min(q,opt),max(q,opt));
                }
                // The extrema over all children validate the box even if
                // the proposed chosen action fails the subsequent audit.
                l[r]-=w*b0;u[r]-=w*a0;
                z.overlaps+=tight;
            }
        }
        z.live++;
        W dl=min(pass,2*l[0]),du=min(pass,2*u[0]);
        if(2*u[0]<=pass)z.takes++;
        else if(2*l[0]<pass)z.badTake++;
        for(int r=0;r<4;r++){
            W v=l[r],w=u[r];
            if(r){
                if(l[r]<du){
                    if(u[r]>dl)z.badOffer++;
                    else z.offers++;
                }
                v=max(v,dl);w=max(w,du);
            }
            int i=4*s+r;
            if(36*lower(i)>v||36*upper(i)<w)z.badBox++;
            z.maxWidth=max(z.maxWidth,hi(i)-lo(i));
        }
    }
    // Express a row as a weighted sum of child variables with exact
    // constants collected. Each comparison below is checked afresh, with
    // no assumption that the pending list of row equalities is true.
    bool form(int i,Form& expr)const{
        if(lower(i)==upper(i)){expr.constant=36*lower(i);return true;}
        int s=i/4,r=i%4,k=other(r);
        Men a=all[s/m],b=all[s%m];
        W l=0,u=0;
        bool ok=true;
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            auto t=legal(a,b,d,e);
            int w=1+(d!=e);
            int child=choose(t,k);
            W x0=lower(child),x1=upper(child);
            for(int j=0;j<t.count;j++){
                int q=4*t.ends[j]+k;
                if(q!=child && lower(q)<upper(child))ok=false;
                x0=min(x0,lower(q));x1=min(x1,upper(q));
            }
            l-=w*x1;u-=w*x0;
            if(lower(child)==upper(child))expr.constant-=w*lower(child);
            else expr.terms[child]-=w;
        }
        if(!r || l>=36*min(scale,2*upper(4*s)))return ok;
        if(u>36*min(scale,2*lower(4*s)))return false;
        expr={};
        if(2*lower(4*s)>=scale){expr.constant=pass;return true;}
        if(2*upper(4*s)>scale)return false;
        if(!form(4*s,expr))return false;
        expr.constant*=2;
        for(auto &p:expr.terms)p.second*=2;
        return true;
    }
};
int main(int argc,char**argv)try{
    bool single=argc==5 && string(argv[4])=="single";
    require(argc==4+int(single),"check_fine N fine.raw corrections.txt [single]");
    int n=stoi(argv[1]);
    Cert c(n,argv[2],argv[3],single);
    vector<Stats> rows(c.m);
    #pragma omp parallel for schedule(dynamic)
    for(int a=1;a<c.m;a++){
        uint32_t bad=mirror(c.all[a]);
        for(int b=1;b<c.m;b++)if(!(c.all[b].used&bad))c.inspect(a*c.m+b,rows[a]);
    }
    Stats all;
    for(const auto& z:rows){
        all.live+=z.live;all.offers+=z.offers;all.takes+=z.takes;
        all.overlaps+=z.overlaps;all.badBox+=z.badBox;
        all.badOffer+=z.badOffer;all.badTake+=z.badTake;
        all.maxWidth=max(all.maxWidth,z.maxWidth);
        all.unresolved.insert(all.unresolved.end(),z.unresolved.begin(),z.unresolved.end());
    }
    auto &p=all.unresolved;
    sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());
    int unsolved=0;
    for(auto [i,j]:p){
        Form a,b;
        if(!c.form(i,a)||!c.form(j,b)||a!=b){
            if(++unsolved<=15)cerr<<"outstanding "<<i<<" "<<j<<"\n";
        }
    }
    cout<<"boards="<<all.live<<" width="<<all.maxWidth<<"/"<<M
        <<" corrections="<<c.refined<<" overlaps="<<all.overlaps<<" identities="<<p.size()<<"\n";
    cout<<"orderedChoices="<<I(all.live)*144<<" offerDecisions="<<3*all.live
        <<" offers="<<all.offers<<" distinctResponses="<<all.live<<" takes="<<all.takes<<"\n";
    cout<<"errors box="<<all.badBox<<" checker="<<unsolved<<" offer="<<all.badOffer
        <<" response="<<all.badTake<<endl;
    require(all.live==(n==1?601:n==2?106552:7953353) && !all.badBox && !unsolved
        && !all.badOffer && !all.badTake,"incomplete proof");
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
