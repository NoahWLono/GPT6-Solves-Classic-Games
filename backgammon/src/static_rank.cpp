#include "static_rank.hpp"
#include <iostream>
#include <random>
#include <string>
using namespace std;
using namespace doublesix;
static string show(Index x){
    string s;
    do{s.push_back('0'+x%10);x/=10;}while(x);
    reverse(s.begin(),s.end());
    return s;
}
static Index indexOf(const string& s){
    Index x=0;
    for(char c:s){
        if(c<'0'||c>'9'||x>((~Index(0))-(c-'0'))/10)
            throw invalid_argument("unsigned index");
        x=x*10+(c-'0');
    }
    return x;
}
static Placement roundtrip(const StaticRank& t,Index j){
    auto b=t.unrank(j);
    if(t.rank(b)!=j)throw runtime_error("rank mismatch");
    return b;
}
int main(int argc,char**argv)try{
    if(argc<2||argc>3)throw invalid_argument("static_rank men[a] [random trials]");
    string men=argv[1];
    bool after=men.ends_with("a");
    int n=stoi(men);
    StaticRank t(n,after);
    if(after&&t.size()>(Index(1)<<64))throw runtime_error("64-bit limit");
    cout<<n<<' '<<show(t.size())<<'\n';
    if(argc==2){
        string s;
        while(cin>>s){
            auto b=roundtrip(t,indexOf(s));
            if(after&&t.rank64(b)!=indexOf(s))throw runtime_error("rank64");
            cout<<s;
            for(auto& player:b)for(auto x:player)cout<<' '<<int(x);
            cout<<'\n';
        }
    }else{
        mt19937_64 rng(0xd06b1e6ULL);
        int trials=stoi(argv[2]);
        for(int i=0;i<trials;i++){
            Index r=rng();r=(r<<64)|rng();
            roundtrip(t,r%t.size());
        }
        cout<<"roundtrips="<<trials<<" seed=0xd06b1e6 passed\n";
    }
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
