// Exact full-home money equity in two passes. All prices = 2 + equity
// in roller units, in radix 36^3 (the top word has scale 36^2).
#include "stripe_checkpoint.hpp"
#include "cone.hpp"
#include <chrono>
#include <atomic>
namespace {
using namespace stripe;
struct Ref{
    const Word *p;
    int w;
};
inline bool smaller(Ref a,Ref b){
    if(a.p[0]!=b.p[0])return a.p[0]<b.p[0];
    for(int t=1;t<min(a.w,b.w);t++)
        if(a.p[t]!=b.p[t])return a.p[t]<b.p[t];
    for(int t=a.w;t<b.w;t++)if(b.p[t])return true;
    return false;
}
inline void add(unsigned *sum,Ref r,int wt){
    #pragma omp simd
    for(int k=0;k<r.w;k++)sum[k]+=wt*r.p[k];
}
inline void average(Price &x,unsigned *p,int w){
    // Move each residue to the next lower place before propagating
    // borrows from the subtraction. All divisions are exact.
    require(p[w-1]%36==0,"insufficient scale");
    unsigned c=0;
    for(int k=w-1;k>0;k--){
        unsigned v=p[k]/36+p[k-1]%36*unit+c;
        c=(v+radix-1)/radix;x[k]=c*radix-v;
    }
    unsigned sub=p[0]/36+c;
    require(sub<=4*unit,"price out of range");
    x[0]=4*unit-sub;
}
inline Price offer(const Price& a,int w){
    // Clamp to zero when taking would produce a price below any roll.
    Price d{};
    if(a[0]>=5*unit/2){d[0]=3*unit;return d;}
    if(a[0]<unit)return d;
    unsigned carry=0;
    for(int k=w;k-->0;){
        unsigned v=2*a[k]+carry;
        carry=v>=radix;d[k]=v-carry*radix;
    }
    d[0]-=2*unit;
    return d;
}
constexpr int wt[21]={1,2,2,2,2,2,1,2,2,2,2,1,2,2,2,1,2,2,1,2,1};
struct Sweep{
    mutable atomic<bool> invalid=false;
    const Config& cf;
    const Cone& query;
    const bg::Graph& g;
    Schedule a;
    int n;
    Cache cache;
    vector<int> start;
    vector<Id> edges;
    vector<Pair> x,y;
    Section section;
    Snapshot snap;
    Mask mask;
    RowHash digest;
    ifstream read;
    ofstream write,cert,full;
    Sweep(const Config& c,const bg::Graph& graph,const Cone& q):cf(c),query(q),g(graph),
        a(g.next,g.depth),n(a.n),cache(a,c.cap,c.dir),start(n),
        x(n),y(n),section(n),snap(cf,a),mask(cf.mask,query.originalCount){
        edges.reserve(g.edges+21*n);
        for(int i=1;i<n;i++){
            auto p=cache.c[0].get(i);
            p[0]=g.men[i]==cf.men?0:unit;
            p[1]=cf.center?unit:p[0];
            start[i]=edges.size();
            for(const auto &v:g.next[i]){
                require(v.size()&&v.size()<=65535,"roll count");
                edges.push_back(v.size());edges.insert(edges.end(),v.begin(),v.end());
            }
        }
        if(cf.resume)snap.load(cf,cache);
        if(cf.stop)require(cf.stop>snap.row()&&cf.stop<n-1,"stop");
        auto mode=ios::binary|(cf.resume?ios::app:ios::trunc);
        cert.open(cf.base()+".rows",mode);require(bool(cert),"rows");
        if(cf.dump){full.open(cf.base()+".full",mode);require(bool(full),"dump");}
        if(cf.center){
            read.open(cf.path+".book",ios::binary);
            read.seekg(snap.offset());require(bool(read),"read offer book");
        }else{
            write.open(cf.path+".book",mode);require(bool(write),"write offer book");
            if(cf.resume)mask.skip(before(snap.row()+1,n));
        }
    }
    template<bool forward,bool center>
    Pair calc(int i,int j,int w)const{
        auto child=[&](int k,Ref &l,Ref &r){
            if constexpr(forward){
                auto &col=cache.c[k];
                const Word *v=col.get(j);
                l={v,col.w};r={v+col.w,col.w};
            }else{l={x[k][0].data(),w};r={x[k][1].data(),w};}
        };
        alignas(64) unsigned s[2][maxw]={};
        auto ids=edges.data()+start[forward?i:j];
        for(int h=0;h<21;h++){
            auto end=ids+1+*ids;ids++;
            Ref l,r;child(*ids++,l,r);
            while(ids<end){
                Ref t,u;child(*ids++,t,u);
                if(smaller(t,l))l=t;
                if(smaller(u,r))r=u;
            }
            add(s[0],l,wt[h]);add(s[1],r,wt[h]);
        }
        Pair out{};
        average(out[0],s[center?0:1],w);
        average(out[1],s[center?1:0],w);
        if constexpr(center){
            auto &ticket=forward?section.left[j]:section.right[j];
            for(auto &v:out)if(v<ticket.d){
                if(ticket.type<cash)invalid=true;
                v=ticket.d;
            }
        }else{
            auto d=offer(out[0],w);
            if(out[1]<d)out[1]=d;
        }
        return out;
    }
    void record(const Price &a,int w){
        bool exact=mask.bit();
        auto d=offer(a,w);
        if(d[0]==3*unit){section.put(cash);snap.passed()++;}
        else if(trim(d.data(),w)==0){section.put(0);snap.forced()++;}
        else if(exact){section.put(d);snap.exact()++;}
        else{
            // Round up to 1/64 with all later digits taken into account.
            constexpr unsigned div=(unsigned(unit)*radix)/64;
            unsigned v=unsigned(d[0])*radix+d[1];
            unsigned q=v/div+(v%div!=0||trim(d.data()+2,max(0,w-2))!=0);
            require(q<=192,"ticket range");
            section.put(q);snap.omitted()++;
        }
    }
    template<bool center> void row(int i){
        int w=a.widths[i];
        cache.begin(i);
        if constexpr(center)section.read(read,i);
        else section.clear();
        #pragma omp parallel
        {
            #pragma omp for schedule(static)
            for(int j=0;j<n;j++){
                if(j>=i)x[j]=calc<true,center>(i,j,w);
                else if(!j||a.last[j]>i){
                    auto &b=cache.c[j];
                    auto v=b.get(i);
                    x[j]={};
                    for(auto &p:x[j]){
                        copy_n(v,min(w,b.w),p.data());
                        for(int k=w;k<b.w;k++)require(!v[k],"unrepresentable");
                        v+=b.w;
                    }
                }
            }
            #pragma omp for schedule(dynamic,256)
            for(int j=i+1;j<n;j++){
                y[j]=calc<false,center>(i,j,w);
                if(a.first[i]){
                    auto v=cache.c[i].get(j);
                    for(auto &p:y[j]){copy_n(p.data(),w,v);v+=w;}
                }
            }
        }
        require(!invalid,"proposed omission invalid");
        cache.end(i);
        digest.start();
        auto block=[&](const Pair *p,int k,bool left){
            digest.add(p,U(k)*sizeof(Pair));
            if(cf.dump)full.write((const char*)p,U(k)*sizeof(Pair));
            if constexpr(!center)for(int j=0;j<k;j++){
                if(query.active())mask.skip(left?query.at(i,i+j):query.at(i+1+j,i));
                record(p[j][0],w);
            }
        };
        block(x.data()+i,n-i,true);block(y.data()+i+1,n-i-1,false);
        if constexpr(!center)section.write(write,i);
        digest.add(section.codes.data(),section.codes.size());
        auto sum=digest.finish();cert.write((const char*)sum.data(),sum.size());
        require(cert&&(!cf.dump||full),"write row");
    }
    void flush(){
        cert.flush();if(cf.dump)full.flush();
        if(!cf.center)write.flush();
        require(cert&&(!cf.dump||full)&&(cf.center||write),"flush");
    }
    void run(){
        auto t=chrono::steady_clock::now();
        for(int i=snap.row()+1;i<n;i++){
            if(cf.center)row<true>(i);else row<false>(i);
            if(query.active()&&query.answers(i,cache.c[0].get(query.b),x,y)){
                flush();
                for(int k=1;k<n;k++)if(cache.c[k].disk)
                    require(!remove(cache.path(k).c_str()),"query spill cleanup");
                return;
            }
            if(i%512==0||i==n-1||i==cf.stop){
                flush();
                snap.offset()=cf.center?U(read.tellg()):U(write.tellp());
                cout<<"row="<<i<<" pairs="<<before(i+1,n)<<" ram="<<cache.ram
                    <<" disk="<<cache.disk<<" book="<<snap.offset()<<" transfers="<<cache.spills
                    <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
                if(i==cf.stop){snap.save(cf,cache,i);cout<<"checkpoint"<<endl;return;}
            }
        }
        cache.close();
        if(cf.center)require(read.peek()==EOF,"book trailing frames");
        else{
            mask.close();
            cout<<"full="<<snap.exact()<<" cash="<<snap.passed()<<" discarded="<<snap.omitted()
                <<" below="<<snap.forced()<<endl;
        }
        cout<<"exact="<<2*before(n,n)<<" disk_peak="<<cache.peak
            <<" spilled_bytes="<<cache.io<<endl;
    }
};
}
int main(int argc,char**argv)try{
    Config cf(argc,argv);
    Scratch scratch(cf.dir);
    bg::Graph g(cf.n);
    Cone query(g,cf.query);
    Sweep s(cf,g,query);
    s.run();
}catch(const exception&e){cerr<<e.what()<<endl;return 1;}
