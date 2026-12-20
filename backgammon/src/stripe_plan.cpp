#include "stripes.hpp"
#include <iomanip>
using namespace stripe;
int main(int argc,char **argv){
    if(argc<3)throw invalid_argument("stripe_plan N capMB ...");
    bg::Graph g(stoi(argv[1]));
    Schedule a(g.next,g.depth);
    for(int m=2;m<argc;m++){
        Cache cache(a,stoull(argv[m])*1000000,"",true);
        size_t peak=0;
        for(int i=1;i<a.n;i++){
            cache.begin(i);
            if(cache.peak>peak)peak=cache.peak;
            if(m==2&&(i%4096==0||i==a.n-1))cout<<"i="<<i<<" ram="<<cache.ram<<" disk<raw>="<<cache.disk<<endl;
            cache.end(i);
        }
        cache.close();
        cout<<"capMB="<<argv[m]<<" high="<<cache.high<<" disk<raw>="<<cache.peak
            <<" writes<raw>="<<cache.io<<" spills="<<cache.spills<<endl;
    }
}
