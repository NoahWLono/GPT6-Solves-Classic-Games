#include "factor_ops.hpp"
using namespace factor;
using namespace std;
template<class T>
void plan(int n){
    using Core=Ops<T>;
    Domain gr(n,Core::slots);
    Size blocks=Size(gr.groups-gr.first)*gr.m;
    Size tally[Core::slots+1]={};
    typename Core::Block leaf;
    for(int g=gr.first;g<gr.groups;g++){
        typename Core::Kernel kernel(gr,g,false,1,1,nullptr,&leaf);
        for(auto &r:gr.turn)
            tally[__builtin_popcount(kernel.valid(r))]++;
    }
    Size active=blocks-tally[0];
    Size space=active*sizeof(typename Core::Block)+blocks*4+2*gr.live*sizeof(T)+4*gr.m*Size(sizeof(typename Core::Block));
    cout<<"lanes="<<Core::slots<<" m="<<gr.m<<" nb="<<gr.nb<<" live="<<gr.live<<" bars="<<blocks
        <<" active="<<active<<" fraction="<<double(active)/blocks<<" bytes="<<space<<" tally=";
    for(int i=0;i<=Core::slots;i++)cout<<(i?" ":"")<<tally[i];
    cout<<"\n";
}
int main(){plan<U>(4);plan<Size>(4);}
