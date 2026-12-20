// Validate the sparse hit filter without an equity table. Every live
// hit lane must have a child row, and that row must precede its reader.
#include "factor_grid.hpp"
using namespace factor;
using Table = Coupled<Size>;
using Kernel = Table::Kernel;

void verify(int n){
    Table t(n,false,false);
    auto need=t.after_hit();
    Size rows=0,visible=0,checks=0,expected=0;
    for(int i=1;i<t.m;++i){
        Side x=t.side[i];
        bool valid=false;
        for(int p:x)if(p>=1&&p<=24&&count(x.begin(),x.end(),p)==1)
            valid|=(x[3]<25||p>=19);
        insist(bool(need[i])==valid,"hit characterization");
        rows+=valid;
        U occ=0;
        for(int p:x)if(p>0&&p<25)occ|=1u<<p;
        for(auto &list:t.turn[i].play)for(int z=0;z<list.count;++z){
            int q=list.a[z].point;
            if(!q||((occ>>(25-q))&1))continue;
            // Force a single blot at q. The remaining checkers have
            // off, bar and 23 - popcount(occ) points to choose from.
            expected+=Domain::choose(n+23-popcount(occ),n-1);
        }
    }
    Table::Block leaf;
    for(int g=0;g<t.groups;++g){
        Kernel k(t,g,false,t.bias,t.S,nullptr,&leaf);
        k.directory=t.directory.data();
        for(int i=1;i<t.m;++i){
            unsigned live=k.valid(t.turn[i]);
            visible+=popcount(live);
            if(!live)continue;
            for(const auto &list:t.turn[i].play)for(int z=0;z<list.count;z++){
                auto [u,q]=list.a[z];
                auto &p=k.plan[q];
                unsigned bits=p.hit&live;
                if(!bits)continue;
                auto v=k.remap(p,u);
                Table::Core::Row address;
                _mm512_store_si512(address.x,v.offset);
                for(;bits;bits&=bits-1){
                    int lane=countr_zero(bits);
                    int y=g*8+lane;
                    int child=t.next[y][q];
                    insist(child>=t.nb&&child<t.m&&u<i,"step");
                    int block=child/8;
                    insist(block==g||t.level[block]<t.level[g],"precedence");
                    U id=t.directory[Size(block-t.first)*t.m+u];
                    insist(id>0&&id<t.numBars,"missing block");
                    auto ref=address.x[lane];
                    if(v.first<0)insist(ref==id*19*8+child%8,"gather");
                    else{
                        insist(ref%8==Size(child%8),"permuted lane");
                        insist((ref>=8?U(v.second):U(v.first))==id,"permuted block");
                        if(v.same>=0)insist(v.same%8==child%8,"broadcast");
                    }
                    checks++;
                }
            }
        }
    }
    insist(visible==t.live&&checks==expected,"hit totals");
    cout<<"n="<<n<<" live="<<visible<<" targetSides="<<rows
        <<" omittedSides="<<t.m-1-rows<<" hits="<<checks<<" blocks="<<t.numBars<<endl;
}
int main()try{
    for(int n=1;n<=4;n++)verify(n);
}catch(const exception &e){
    cerr<<e.what()<<endl;return 1;
}
