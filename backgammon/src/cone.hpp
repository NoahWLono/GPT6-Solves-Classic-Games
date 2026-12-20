#pragma once
// Restrict a home DAG to the descendants of two particular sides. Preserve
// ordinal IDs for the prices, and absolute stage positions for mask lookup.
#include "pricebook.hpp"
namespace stripe {
struct Cone{
    int a=0,b=0,originalCount=0;
    vector<Id> original;
    vector<char> wanted;
    bool active()const{return a>0;}
    Cone(bg::Graph& g,const string& s):originalCount(g.boards.size()){
        if(s.empty())return;
        auto comma=s.find(',');
        require(comma!=string::npos,"expected query=A,B");
        a=stoi(s.substr(0,comma));b=stoi(s.substr(comma+1));
        int n=originalCount;
        require(0<a&&a<n&&0<b&&b<n,"live query IDs required");
        vector<char> keep(n);
        wanted.resize(n);
        for(auto &r:g.next[a])for(Id k:r)wanted[k]=true;
        keep[a]=keep[b]=true;
        for(int j=n-1;j>0;j--)if(keep[j])
            for(auto &r:g.next[j])for(Id k:r)keep[k]=true;
        vector<Id> rank(n);
        g.edges=0;g.height=0;
        for(int j=0;j<n;j++)if(keep[j]){
            int i=rank[j]=original.size();
            original.push_back(j);
            g.boards[i]=g.boards[j];g.men[i]=g.men[j];g.depth[i]=g.depth[j];
            if(i!=j)g.next[i]=move(g.next[j]);
            for(auto &r:g.next[i]){
                g.edges+=r.size();
                for(auto &k:r)k=rank[k];
            }
            g.height=max(g.height,g.depth[i]);
        }
        n=original.size();
        g.boards.resize(n);g.next.resize(n);g.men.resize(n);g.depth.resize(n);
        a=rank[a];b=rank[b];
        cerr<<"sides="<<n<<" stages="<<min(a,b)<<endl;
    }
    U at(int i,int j)const{
        int l=original[i],r=original[j],small=min(l,r);
        return before(small,originalCount)+(l<=r?r-l:originalCount-2*r+l-1);
    }
    static void show(int key,const Pair &p){
        cout<<"value "<<key;
        for(auto &f:p)for(auto k:f)cout<<' '<<k;
        cout<<'\n';
    }
    bool answers(int i,Word *terminal,const vector<Pair>& x,const vector<Pair>& y)const{
        if(i==1&&wanted[0]){
            Pair t{};t[0][0]=terminal[0];t[1][0]=terminal[1];show(0,t);
        }
        if(i<b&&wanted[original[i]])show(original[i],y[b]);
        if(i==b)for(int j=b;j<int(original.size());j++)if(wanted[original[j]])show(original[j],x[j]);
        if(i!=min(a,b))return false;
        show(-1,a<=b?x[b]:y[a]);
        return true;
    }
};
}
