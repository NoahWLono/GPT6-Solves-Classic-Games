#include "pass_block.hpp"
#include <iostream>
#include <string>
using namespace passblock;

std::string decimal(W n){
    if(n<0)return "-"+decimal(-n);
    std::string out;
    do{out+=char('0'+n%10);n/=10;}while(n);
    std::reverse(out.begin(),out.end());
    return out;
}
int main()try{
    int d;
    I unit;
    while(std::cin>>d){
        Input a,b;
        if(!(std::cin>>unit>>a.k>>b.k))return 2;
        for(auto* z:{&a,&b})for(I& x:z->sum)if(!(std::cin>>x))return 2;
        const Exact sol=solve(unit,d,a,b);
        unsigned rounds;
        auto rounded=tight(unit,d,a,b,rounds);
        for(const auto& side:sol)for(Rat x:side)
            std::cout<<decimal(x.n)<<'/'<<x.d<<' ';
        for(const auto& side:rounded)for(I x:side)std::cout<<x<<' ';
        std::cout<<rounds<<'\n';
    }
    return std::cin.eof()?0:2;
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
