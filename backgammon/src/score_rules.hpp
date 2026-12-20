#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

// Independent semantic check of the entire plan, including table aliases.
namespace chapters_audit {
using namespace std;
using Path=filesystem::path;
inline void require(bool ok,const char* why){
    if(!ok)throw runtime_error(why);
}
struct Key {
    int a,b,used,cube,owner;
    auto operator<=>(const Key&) const=default;
    Key swapped()const{return {b,a,used,cube,-owner};}
    Key taken()const{return {a,b,used,cube*2,-1};}
    bool crawford()const{return !used&&(a==1||b==1);}
};
struct Law{
    int other;
    int win[3];
    int accept;
};
struct Plan {
    Path dir;
    string game;
    int n,cap,count,fields,rate;
    map<Key,int> index;
    vector<Law> laws;
    bool can(Key k)const{
        if(k.owner<0)return false;
        if(game!="match")return k.cube<cap;
        return !k.crawford() && k.a>k.cube;
    }
    int terminal(Key k,int g)const{
        if(game=="late")return -1;
        if(game=="money")return k.used&&k.owner==0?-1:-g;
        int64_t left=int64_t(k.a)-int64_t(k.cube)*g;
        if(left<=0)return -1;
        if(left==k.b)return 0;
        return index.at({int(left),k.b,int(k.used||k.crawford()),1,0});
    }
    explicit Plan(Path path):dir(path){
        ifstream f(dir/"plan");
        string magic,extra;
        require(bool(f>>magic>>n>>game>>cap>>count>>fields)&&magic=="DSCH1","plan header");
        require(n>=1&&n<=3&&count>0&&fields>0&&fields<=count,"domain");
        require(game=="match"||game=="money"||game=="late","mode");
        require(cap>0&&cap<=1<<30&&(game=="match"||!(cap&(cap-1))),"target");
        rate=game=="match"?1:2;
        for(int i=0;i<count;i++){
            Key k;int t;
            require(bool(f>>k.a>>k.b>>k.used>>k.cube>>k.owner>>t)&&t>=1&&t<=fields,"key");
            require(index.emplace(k,t).second,"duplicate key");
        }
        laws.resize(fields+1);
        for(int i=1;i<=fields;i++){
            int row;
            auto& x=laws[i];
            require(bool(f>>row>>x.other>>x.win[0]>>x.win[1]>>x.win[2]>>x.accept)&&
                row==i&&x.other>=1&&x.other<=fields,"equation");
        }
        require(!(f>>extra),"extra fields");
        set<Key> expected;
        if(game=="match"){
            require(int64_t(cap)*cap<=count,"insufficient scores");
            for(int u=0;u<=1;u++)for(int a=1;a<=cap;a++)for(int b=1;b<=cap;b++)
                if(!u||a==1||b==1)expected.insert({a,b,u,1,0});
        }else for(int u=0;u<=1;u++)expected.insert({0,0,u,1,0});
        vector<Key> todo(expected.begin(),expected.end());
        auto need=[&](Key k){if(expected.insert(k).second)todo.push_back(k);};
        while(!todo.empty()){
            auto k=todo.back();todo.pop_back();
            need(k.swapped());
            if(can(k))need(k.taken());
        }
        require(expected.size()==index.size(),"wrong number of contexts");
        set<int> used;
        for(auto k:expected){
            int i=index.at(k);
            used.insert(i);
            const auto& x=laws[i];
            require(x.other==index.at(k.swapped()),"wrong orientation");
            require(x.accept==(can(k)?index.at(k.taken()):0),"offer");
            int base=min(i,x.other);
            auto early=[&](int id){
                if(id>0)require(max(id,laws[id].other)<base,"cycle between layers");
            };
            early(x.accept);
            if(x.accept)require(!laws[x.accept].accept,"repeat offer");
            for(int g=1;g<=3;g++){
                require(x.win[g-1]==terminal(k,g),"terminal or opening");
                early(x.win[g-1]);
            }
        }
        require(used.size()==size_t(fields),"unused field");
        for(int i=1;i<=fields;i++){
            int j=laws[i].other;
            require(laws[j].other==i&&abs(i-j)<=1,"orientation link");
        }
    }
};
}
