// Locate exact equalities or strict inequalities inside overlapping
// positions. This is an untrusted proof generator. The independent checker
// recomputes its own overlap list before accepting any resulting file.
#include "factor_graph.hpp"
#include "factor_prices.hpp"
#include <unordered_map>
namespace {
using namespace factor_audit;
using Big=__uint128_t;
constexpr W D=4738381338321616896ULL; // 36^12
string decimal(Big x){
    if(!x)return "0";
    string v;while(x){v.push_back('0'+x%10);x/=10;}reverse(v.begin(),v.end());return v;
}
struct Terminal{
    const factor::Domain &g;
    U ids[256];int size=0,score=-1;
    explicit Terminal(const factor::Domain &graph):g(graph){}
    void generate(int a,int b,int d,int e,int left,int priority){
        if(left){
            bool played=false;
            auto &l=g.turn[a].play[d];
            for(int i=0;i<l.count;i++){
                auto v=l.a[i];int t=g.next[b][v.point];if(t<0)continue;
                played=true;generate(v.child,t,e,e,left-1,priority+d+8);
            }
            if(played)return;
        }
        if(priority<score)return;
        if(priority>score){size=0;score=priority;}
        need(size<256,"trace overflow");
        ids[size++]=a?b*g.m+a:g.award(b,false)-1;
    }
    void get(U id,int d,int e){
        size=0;score=-1;
        int a=id/g.m,b=id%g.m;
        generate(a,b,d,e,d==e?4:2,0);
        if(d!=e)generate(a,b,e,d,2,0);
        need(size>0,"empty decision");
    }
};
struct Solve:Prices{
    factor::Domain graph;
    unordered_map<U,Big> exact;
    vector<int8_t> used;
    W ambiguous=0,unequal=0,uncertain=0,cycles=0,inexact=0;
    int maxdepth=0;
    Solve(int count,bool late):Prices(count,late),graph(n,8),used(W(m)*m){
        need(graph.m==m,"wrong side count");
    }
    U select(const Terminal &z)const{
        U i=z.ids[0];
        for(int j=1;j<z.size;j++){
            U k=z.ids[j];
            if(pair(table[k].r,k)<pair(table[i].r,i))i=k;
        }
        return i;
    }
    bool point(U i,Big &out,int depth=0){
        if(table[i].l==table[i].r){out=Big(D)*table[i].l;return true;}
        if(used[i]==1){out=exact.at(i);return true;}
        if(used[i]||depth>24){
            if(used[i]==-1)cycles++;
            return false;
        }
        maxdepth=max(maxdepth,depth);
        used[i]=-1;
        Terminal moves(graph);
        Big sum=0;
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++){
            moves.get(i,d,e);
            U best=select(moves);
            Big v;
            if(!point(best,v,depth+1)){used[i]=-2;return false;}
            for(int j=0;j<moves.size;j++){
                U k=moves.ids[j];
                if(k==best||Big(table[k].l)*D>=v)continue;
                Big p;
                if(!point(k,p,depth+1)){used[i]=-2;return false;}
                v=min(v,p);
            }
            sum+=(1+(d!=e))*v;
        }
        if(sum%36){inexact++;used[i]=-2;return false;}
        out=Big(2*bias)*D-sum/36;
        need(Big(table[i].l)*D<=out&&out<=Big(table[i].r)*D,"potential correction outside table");
        exact[i]=out;used[i]=1;
        return true;
    }
    void inspect(Flag row){
        Terminal moves(graph);
        U bit=1;
        for(int d=0;d<6;d++)for(int e=0;e<=d;e++,bit*=2)if(row.mask&bit){
            ambiguous++;moves.get(row.at,d,e);
            U best=select(moves);
            bool failure=false;
            for(int j=0;j<moves.size;j++){
                U k=moves.ids[j];
                if(k==best||table[k].l>=table[best].r)continue;
                Big a=0,b=0;
                bool left=point(best,a),right=point(k,b);
                if(left&&right){unequal+=a!=b;continue;}
                if(!failure&&uncertain<15)
                    cerr<<"unresolved board="<<row.at<<" dice="<<d+1<<","<<e+1
                        <<" children="<<best<<","<<k<<endl;
                failure=true;
            }
            uncertain+=failure;
        }
    }
    void run(const string &flags,const string &file){
        ifstream f(flags,ios::binary);
        need(bool(f),"open flags");
        Flag row;
        while(f.peek()!=EOF){
            need(bool(f.read((char*)&row,sizeof row)),"short flags");
            U i=row.at;
            need(i<U(m*m)&&i/m&&i%m&&legal(i/m,i%m)&&row.mask&&row.mask<(1u<<21),"flag format");
            inspect(row);
        }
        ofstream out(file);
        for(U i=0;i<used.size();i++)if(used[i]==1)
            out<<i<<" "<<decimal(exact.at(i)-Big(D)*table[i].l)<<"\n";
        out.close();need(bool(out),"write corrections");
        cout<<"flagged="<<ambiguous<<" unequalTraces="<<unequal<<" unresolved="<<uncertain
            <<" corrections="<<exact.size()<<" depth="<<maxdepth<<" cycles="<<cycles
            <<" offGrid="<<inexact<<endl;
    }
};
}
int main(int argc,char **argv)try{
    bool late=argc==6&&string(argv[5])=="late";
    need(argc==5+int(late),"factor_refine N base flags file [late]");
    Solve proof(stoi(argv[1]),late);proof.open(argv[2]);proof.run(argv[3],argv[4]);
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
