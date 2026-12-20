// Staged exact races. At most eight men remain on each side. All side
// IDs are colex ranks of multiset distances with leading zero padding.
#pragma once
#include <cstdint>
#include <array>
#include <vector>
#include <algorithm>
#include <span>
#include <stdexcept>
#include <iostream>
#include <limits>
namespace racegame {
using Id=std::uint32_t;
using U=std::uint64_t;
using Tile=std::array<std::uint8_t,8>;
inline void ensure(bool x,const char* msg){if(!x)throw std::runtime_error(msg);}
struct Order{
    int n;
    Id c[34][10]{};
    Id size[25]{};
    int limit;
    explicit Order(int count):n(count),limit(0){
        ensure(n>=1&&n<=8,"race limit");
        for(int i=0;i<=33;i++){
            c[i][0]=1;
            for(int j=1;j<=std::min(i,9);j++)c[i][j]=c[i-1][j-1]+c[i-1][j];
        }
        for(int p=0;p<=24;p++)size[p]=c[p+n][n]-1;
        limit=size[12];
    }
    int far(Id r)const{return int(std::lower_bound(size,size+25,r)-size);}
    Id end(Id i)const{return size[24-far(i)];}
    Id rank(const Tile& a)const{
        Id r=0;
        for(int k=0;k<n;k++)r+=c[a[k]+k][k+1];
        return r;
    }
    Tile tile(Id r)const{
        Tile a{};
        int p=23;
        for(int k=n-1;k>=0;k--){
            while(c[p+k][k+1]>r)--p;
            a[k]=p;
            r-=c[p+k][k+1];
        }
        ensure(!r,"ranking");
        return a;
    }
};
constexpr std::array<int,21> weight={1,2,2,2,2,2,1,2,2,2,2,1,2,2,2,1,2,2,1,2,1};
struct Single{
    Id edge[8];int len=0;
    void add(Id j){edge[len++]=j;}
};
inline Single moves(const Order& o,Tile a,int d){
    Single out;
    int hi=o.n-1;
    if(a[hi]<d){
        a[hi]=0;
        std::rotate(a.begin(),a.begin()+hi,a.begin()+o.n);
        out.add(o.rank(a));
    }else{
        for(int k=0;k<=hi;k++){
            if((k&&a[k]==a[k-1])||a[k]<d||(a[k]==d&&a[hi]>6))continue;
            Tile b=a;b[k]-=d;
            int l=k;
            while(l&&b[l-1]>b[l]){std::swap(b[l-1],b[l]);--l;}
            out.add(o.rank(b));
        }
    }
    ensure(out.len,"unplayable die");
    return out;
}
struct Side{
    std::array<Id,22> ptr;
    int far=0,height=0;
};
struct Graph{
    Order order;
    Id last;
    std::vector<Side> sides;
    std::array<std::vector<Id>,24> pool;
    U edges=0;
    explicit Graph(int count,int maxp):order(count),last(0){
        ensure(maxp>0&&maxp<=23,"point limit");
        last=order.size[maxp];sides.resize(last+1);
        std::vector<std::array<Single,6>> one(last+1);
        std::vector<Id> visited(last+1);
        std::vector<Id> out,tmp;
        Id stamp=0;
        for(Id i=0;i<=last;i++){
            auto& s=sides[i];
            Tile a=order.tile(i);
            ensure(order.rank(a)==i,"colex");
            for(int d=0;d<6;d++)one[i][d]=moves(order,a,d+1);
            if(!i)continue;
            s.far=a[count-1];
            auto& buf=pool[s.far];
            int r=0;
            s.ptr[0]=buf.size();
            for(int d=0;d<6;d++)for(int e=d;e<6;e++){
                out.clear();stamp++;
                auto go=[&](Id k,int x){
                    auto& v=one[k][x];
                    for(int j=0;j<v.len;j++){
                        Id m=v.edge[j];
                        if(visited[m]!=stamp){
                            visited[m]=stamp;out.push_back(m);
                        }
                    }
                };
                auto two=[&](int x,int y){
                    auto& v=one[i][x];
                    for(int j=0;j<v.len;j++)go(v.edge[j],y);
                };
                two(d,e);
                if(d!=e)two(e,d);
                else for(int h=0;h<2;h++){
                    tmp.swap(out);out.clear();stamp++;
                    for(Id k:tmp)go(k,d);
                }
                std::sort(out.begin(),out.end());
                ensure(!out.empty()&&out.back()<i,"race DAG");
                for(Id j:out)s.height=std::max(s.height,1+sides[j].height);
                buf.insert(buf.end(),out.begin(),out.end());
                ensure(buf.size()<std::numeric_limits<Id>::max(),"edge overflow");
                s.ptr[++r]=buf.size();edges+=out.size();
            }
        }
    }
    std::span<const Id> endpoints(Id i,int r)const{
        auto& s=sides[i];
        return {pool[s.far].data()+s.ptr[r],s.ptr[r+1]-s.ptr[r]};
    }
    int width(Id i)const{return (2*sides[i].height+2)/3;}
};

// At stage i, X(j,k) with i<j survives only if a future parent t>i
// of k still fits against j. The earliest such t maximizes the allowed j.
struct Schedule{
    Id stages;
    std::vector<std::vector<std::pair<Id,Id>>> advance;
    std::vector<Id> first;
    U uses=0;
    explicit Schedule(const Graph& g):stages(g.order.limit),
        advance(stages+1),first(stages+1,g.order.size[11]){
        ensure(g.last>=stages,"short graph");
        std::vector<Id> seen(stages+1,0);
        for(Id i=stages;i>0;--i){
            Id end=g.order.size[24-g.sides[i].far];
            for(int r=0;r<21;r++)for(Id k:g.endpoints(i,r))if(k&&seen[k]!=i){
                seen[k]=i;uses++;
                if(first[k]!=end)advance[i].emplace_back(k,first[k]);
                first[k]=end;
            }
        }
    }
};
} // namespace racegame
