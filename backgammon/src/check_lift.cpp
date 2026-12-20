// Check optimality of the (min upper endpoint, smallest ID) contact policy.
// No solver code, supplied transition lists, or big-integer library.
// The small offsets bracketing equal-valued actions are independently read
// on a different grid from the depth-first producer.
#include "audit_turns.hpp"
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
using namespace independent;
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr I grid=I(1)<<56;
constexpr I D=3656158440062976LL;
static_assert(D==36LL*36*36*36*36*36*36*36*36*36);
struct V{I l,u;};
static_assert(sizeof(V)==16 && endian::native==endian::little);
void need(bool b,const char *s){if(!b)throw runtime_error(s);}
struct Check : Walker {
    const vector<V> &db;
    const vector<I> &delta;
    W lower(int i) const {return W(D)*db[i].l+max<I>(0,delta[i]);}
    W upper(int i) const {return delta[i]>=0?lower(i):W(D)*db[i].u;}
    int row(Men a,Men b,int id,I &overlap,I &comparisons) const {
        I lsum=0,usum=0;
        bool point=delta[id]>=0;
        W total=0;
        int error=0;
        for(int d=1;d<=6;d++)for(int e=1;e<=d;e++){
            auto t=legal(a,b,d,e);
            int w=d==e?1:2;
            int chosen=t.ends[0];
            auto best=db[chosen];
            for(int j=1;j<t.count;j++) {
                int child=t.ends[j];
                if(pair(db[child].u,child)<pair(db[chosen].u,chosen)) chosen=child;
                best.l=min(best.l,db[child].l);
                best.u=min(best.u,db[child].u);
            }
            lsum-=w*best.u;
            usum-=w*best.l;
            bool refined=false;
            for(int j=0;j<t.count;j++) {
                int child=t.ends[j];
                if(child!=chosen && db[child].l<best.u) {
                    comparisons++;
                    refined=true;
                    if(lower(child)<upper(chosen))error|=1;
                }
            }
            overlap+=refined;
            if(point) {
                if(lower(chosen)!=upper(chosen))error|=2;
                total-=w*lower(chosen);
            }
        }
        if(point && total!=36*lower(id))error|=4;
        if(36*db[id].l>lsum || 36*db[id].u<usum)error|=8;
        return error;
    }
};
int main(int argc,char **argv) try {
    bool single=argc==5 && string(argv[4])=="single";
    if(argc!=4+int(single))throw invalid_argument("check_lift N db corrections.txt [single]");
    int n=stoi(argv[1]);
    auto side=sides(n);
    int m=int(side.size());
    vector<V> db(m*m);
    ifstream file(argv[2],ios::binary);
    need(bool(file.read((char*)db.data(),db.size()*16))&&file.peek()==EOF,"size");
    I width=0;
    for(auto v:db) {
        need(-3*grid<=v.l && v.l<=v.u && v.u<=3*grid,"bounds");
        width=max(width,v.u-v.l);
    }
    for(int i=0;i<3;i++)
        need(db[i].l==db[i].u && db[i].l==-(single?1:i+1)*grid,"terminal");
    vector<I> delta(m*m,-1);
    ifstream extra(argv[3]);
    need(bool(extra),"missing corrections");
    int last=-1,added=0;
    while(extra>>ws && extra.peek()!=EOF) {
        int i;
        I t;
        need(bool(extra>>i>>t),"format");
        need(last<i && i<m*m && i/m && i%m && !(side[i/m].used&mirror(side[i%m])),"id");
        need(0<=t && t<=W(D)*(db[i].u-db[i].l),"containment");
        delta[i]=t;added++;last=i;
    }
    need(extra.eof(),"correction stream");
    Check c{{m},db,delta};
    I overlap=0,comparisons=0,live=0;
    int error=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:live,overlap,comparisons) reduction(|:error)
    for(int i=1;i<m;i++) {
        uint32_t bad=mirror(side[i]);
        for(int j=1;j<m;j++)if(!(side[j].used&bad)) {
            live++;
            error|=c.row(side[i],side[j],i*m+j,overlap,comparisons);
        }
    }
    cout<<"boards="<<live<<" width="<<width<<"/"<<grid<<" refined="<<added
        <<" checkedDecisions="<<live*21<<" orderedDecisions="<<live*36
        <<" overlapping="<<overlap<<" overlappingTraces="<<comparisons<<" errors="<<error<<"\n";
    need(live==(n==1?601:n==2?106552:7953353)&&!error,"policy not proved");
} catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
