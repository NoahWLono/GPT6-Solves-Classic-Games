#include "race_graph.hpp"
using namespace racegame;
using namespace std;
int main(int argc,char**argv)try{
    if(argc<2||argc>4)throw invalid_argument("race_plan n [max point] [bits]");
    int n=stoi(argv[1]);
    int bits=argc==4?stoi(argv[3]):16;
    ensure(bits==16||bits==32,"digits");
    Graph g(n,argc>=3?stoi(argv[2]):12);
    auto footprint=[&g,bits](Id i)->U{
        if(bits==16)return 8*g.width(i);
        return 16*((g.sides[i].height+2)/3);
    };
    Schedule sc(g);
    auto& o=g.order;
    Id m=o.limit;
    U pairs=0,peak=0,direct=0,rough=0,cells=0,last=0,lastI=0,live=0,step=0,area=0,top=0;
    int height=0;
    vector<U> endOf(m+1);
    for(Id i=1;i<=m;i++){
        U j=o.end(i);
        U z=footprint(i);height=max(height,g.sides[i].height);
        pairs+=2*(j-i)+1;
        ensure(live>=step,"prefix underflow");
        live-=step;
        step-=endOf[i];
        for(auto [k,f]:sc.advance[i]){
            U valid=footprint(k);
            U cut=(j-max<U>(i,f))*valid;
            ensure(sc.first[k]==j&&live>=cut,"edge mismatch");
            sc.first[k]=f;
            live-=cut;
            if(j>i){
                if(j<=m)endOf[j]-=valid;
                if(f<=i)step-=valid;
                else if(f<=m)endOf[f]+=valid;
            }
        }
        if(sc.first[i]>i){
            live+=U(sc.first[i]-i)*z;
            step+=z;
            if(sc.first[i]<=m)endOf[sc.first[i]]+=z;
        }
        if(live>peak){peak=live;lastI=i;}
        area+=z;
        direct=max(direct,area*(j-i));cells=max(cells,U(i)*(j-i));
        rough=max(rough,z*i*(j-i));
        top=max(top,live);
        if(i==o.size[g.sides[i].far]){
            cout<<"farthest="<<g.sides[i].far<<" stage="<<i<<" pairs="<<pairs
                <<" rectangular="<<area*(j-i)<<" trimmed="<<live<<" group_peak="<<top<<'\n';
            U check=0;
            for(Id k=1;k<=i;k++)if(sc.first[k]>i)
                check+=U(sc.first[k]-i)*footprint(k);
            ensure(check==live,"final group size");
            last=live;top=0;
        }
    }
    cout<<"n="<<n<<" pairs="<<pairs<<" cells="<<cells<<" small_height="<<height
        <<" edges="<<g.edges<<" uses="<<sc.uses<<" last="<<last<<" rough="<<rough
        <<" rectangular="<<direct<<" peak="<<peak<<" where="<<lastI<<" bits="<<bits<<endl;
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
