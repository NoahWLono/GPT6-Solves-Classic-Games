// Verify the selected policy using independently generated legal moves
// and the ordinal ranks of exact child equities from check_system.py.
#include "audit_turns.hpp"
#include <fstream>
#include <iostream>
#include <stdexcept>

using namespace independent;
using namespace std;
namespace {
constexpr int m=351,N=m*m;
void check(bool p,const char *msg){if(!p)throw runtime_error(msg);}
}
int main(int argc,char**argv)try{
    static_assert(endian::native==endian::little);
    if(argc!=2)throw invalid_argument("check_order policy.bin < ranks.bin");
    vector<uint32_t> order(N);
    check(bool(cin.read((char*)order.data(),N*4))&&cin.peek()==EOF,"rank input");
    ifstream policy(argv[1],ios::binary);
    auto all=sides(2);
    Walker generate{m};
    int decisions=0,boards=0,ties=0,alternatives=0,dances=0;
    for(int i=0;i<3;i++)check(order[i]!=0,"terminal rank");
    for(int id=3;id<N;id++){
        Men a=all[id/m],b=all[id%m];
        bool valid=a.used&&b.used&&!(mirror(a)&b.used);
        check(valid==(order[id]!=0),"coverage");
        if(!valid)continue;
        uint32_t row[22];
        check(bool(policy.read((char*)row,sizeof(row)))&&row[0]==uint32_t(id),"record");
        boards++;
        int at[7][7]={},k=0;
        for(int d=1;d<=6;d++)for(int e=d;e<=6;e++)at[d][e]=at[e][d]=++k;
        for(int d=1;d<=6;d++)for(int e=1;e<=6;e++){
            uint32_t chosen=row[at[d][e]];
            check(chosen<N&&order[chosen],"unknown selection");
            auto t=generate.legal(a,b,d,e);
            bool found=false,tie=false,choice=false;
            for(int j=0;j<t.count;j++){
                int target=t.ends[j];
                check(target>=0&&target<N&&order[target],"unknown successor");
                check(order[chosen]<=order[target],"better opponent value available");
                if(chosen==uint32_t(target))found=true;
                else{
                    choice=true;
                    if(order[chosen]==order[target])tie=true;
                }
            }
            check(found,"illegal selection");
            decisions++;ties+=tie;alternatives+=choice;dances+=t.best==0;
        }
    }
    check(policy.peek()==EOF&&boards==106552,"policy size");
    cout<<"boards="<<boards<<" orderedRolls="<<decisions<<" withChoice="<<alternatives
        <<" withExactAlternative="<<ties<<" dances="<<dances<<endl;
}catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
