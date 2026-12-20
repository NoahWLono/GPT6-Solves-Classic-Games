// All four money rights. One frozen pair takes both permanent names into
// account. In the ordered sweep the physical pair (A,B) is visited once,
// computing the high oriented values for A on roll and low for B on roll.
#include "contact_graph.hpp"
#include "pass_block.hpp"
#include <numeric>
#include <tuple>

namespace {
using namespace passblock;
constexpr I S=I{1}<<56;
using Clock=chrono::steady_clock;
using FileRow=array<I,8>;
static_assert(endian::native==endian::little&&sizeof(FileRow)==64);
void insist(bool ok,const char* msg){if(!ok)throw runtime_error(msg);}
int pips(const Side& side){return accumulate(side.begin(),side.end(),0);}

struct Graph {
    Boards g;
    int n;
    bool late;
    vector<int> order, seeds;
    vector<uint32_t> edges;
    vector<size_t> offset;
    vector<Block> z;
    explicit Graph(int men,bool singles):g(men),n(g.N),late(singles),offset(n*n),z(n*n){
        for(int t=0;t<3;t++)for(auto& side:z[t])for(int r=0;r<4;r++)
            side[r]=-(late||r==3?1:t+1)*S;
        vector<int> pip(n);
        for(int i=0;i<n;i++)pip[i]=pips(g.side[i]);
        Generator moves(g);
        for(int a=1;a<n;a++)for(int b=1;b<n;b++)if(g.valid(a,b)){
            int id=a*n+b;
            order.push_back(id);
            if(g.side[a][2]==25)seeds.push_back(id);
            for(int i=0;i<2;i++)z[id][i].fill(i?-3*S:3*S);
            offset[id]=edges.size();
            moves.emit(a,b,edges);
            // Every nonempty move decreases the mover's pips. A change
            // to the nonmover is an increase and leaves a bar checker.
            for(auto k=offset[id];k<edges.size();k++){
                int to=edges[k]&mask;
                if(to<3||to==b*n+a)continue;
                int x=to%n,y=to/n;
                insist(pip[x]<pip[a] && (y==b||(pip[b]<pip[y]&&g.side[y][2]==25)),
                       "invalid feedback order");
            }
        }
        stable_sort(order.begin(),order.end(),[&](int x,int y){
            return pair(pip[x/n],pip[x%n])<pair(pip[y/n],pip[y%n]);
        });
    }
    int reverse(int id)const{return id%n*n+id/n;}
    Input moved(int id,int reversed,int who)const{
        Input a{};
        auto p=edges.data()+offset[id];
        for(int w:weights){
            auto end=p+(*p>>24);
            int child=*p++&mask;
            if(child==reversed){
                insist(p==end,"pass and move together");
                a.k+=w;
                continue;
            }
            Row best=z[child][1-who];
            while(p<end){
                const Row& r=z[*p++][1-who];
                for(int t=0;t<4;t++)best[t]=min(best[t],r[t]);
            }
            for(int t=0;t<4;t++)a.sum[t]-=w*best[t<2?1-t:t];
        }
        return a;
    }
    void save(const string& name)const{
        if(name=="-")return;
        ofstream out(name+".tmp",ios::binary);
        for(const auto& x:z){
            FileRow r;
            for(int i=0;i<4;i++){
                r[2*i]=x[1][i];r[2*i+1]=x[0][i];
            }
            out.write(reinterpret_cast<const char*>(r.data()),sizeof(r));
        }
        out.close();
        insist(out&&rename((name+".tmp").c_str(),name.c_str())==0,"price output");
    }

    // DSPS1. Only the four high prices when player 0 is on roll and on
    // the bar survive an ordered restart. The next sweep restores the
    // entire table. Hash checkpoints before resuming a trusted run.
    using Header=array<uint64_t,8>;
    Header header(uint64_t iteration)const{
        return {0x3153505344ULL,uint64_t(g.n),late,S,iteration,order.size(),seeds.size(),4};
    }
    void checkpoint(const string& dst,int k)const{
        ofstream f(dst+".tmp",ios::binary);
        Header h=header(k);
        f.write(reinterpret_cast<const char*>(&h),sizeof(h));
        for(int i:seeds)f.write(reinterpret_cast<const char*>(&z[i][0]),sizeof(Row));
        f.close();
        insist(f&&rename((dst+".tmp").c_str(),dst.c_str())==0,"checkpoint write");
    }
    int resume(const string& path){
        ifstream f(path,ios::binary);
        Header h{};
        f.read(reinterpret_cast<char*>(&h),sizeof(h));
        insist(f&&h==header(h[4])&&h[4]<1'000'000,"checkpoint header");
        for(int i:seeds){
            Row& a=z[i][0];
            f.read(reinterpret_cast<char*>(&a),sizeof(Row));
            for(I v:a)insist(v>=-3*S&&v<=3*S,"checkpoint range");
        }
        insist(f&&f.peek()==EOF,"checkpoint length");
        return int(h[4]);
    }
    void run(const string& path,const string& mode,int count,bool restart,I goal){
        bool ranked=mode=="rank", frozen=mode=="block";
        insist(ranked||frozen||mode=="plain","unknown method");
        insist(!restart||(ranked&&path!="-"),"restart needs ranked file");
        int prev=restart?resume(path+".seed"):0;
        vector<Block> buffer;
        if(!ranked)buffer=z;
        auto start=Clock::now();
        vector<Block>& dest=ranked?z:buffer;
        for(int k=prev+1;k<=prev+count;k++){
            uint64_t corrections=0,idles=0;
            unsigned peak=0;
            for(int id:order){
                int rev=reverse(id);
                const auto a=moved(id,rev,0),b=moved(rev,id,1);
                unsigned loops=0;
                auto r=ranked||frozen?tight(S,36,a,b,loops):Block{
                    once(S,36,a,z[rev][1],true),once(S,36,b,z[id][0],false)};
                if(a.k||b.k)idles++;
                corrections+=loops;
                peak=max(peak,loops);
                for(int t=0;t<4;t++)
                    insist(r[0][t]<=z[id][0][t]&&r[1][t]>=z[rev][1][t],"bound grew");
                dest[id][0]=r[0];
                dest[rev][1]=r[1];
            }
            if(!ranked)z.swap(buffer);
            Row widths{};
            for(int id:order)for(int t=0;t<4;t++){
                I w=z[id][0][t]-z[id][1][t];
                insist(w>=0,"reversed interval");
                widths[t]=max(widths[t],w);
            }
            I gap=*max_element(widths.begin(),widths.end());
            bool stop=k==prev+count||gap<=goal;
            if(k==prev+1||k%10==0||stop){
                cout<<"sweep="<<k<<" widths="<<widths[0]<<","<<widths[1]<<","
                    <<widths[2]<<","<<widths[3]<<" correcting="<<corrections
                    <<" max="<<peak<<" withPass="<<idles<<" sec="
                    <<chrono::duration<double>(Clock::now()-start).count()<<endl;
                if(ranked&&path!="-")checkpoint(path+".seed",k);
            }
            if(stop){save(path);break;}
        }
    }
};
}
int main(int argc,char**argv)try{
    if(argc<5)throw invalid_argument(
        "block_sweep N path plain|block|rank steps [late] [resume] [goal=128]");
    int n=stoi(argv[1]),steps=stoi(argv[4]);
    bool late=false,resume=false;
    I goal=128;
    for(int i=5;i<argc;i++){
        string c=argv[i];
        if(c=="late")late=true;
        else if(c=="resume")resume=true;
        else if(c.starts_with("goal="))goal=stoll(c.substr(5));
        else throw invalid_argument(c);
    }
    insist(steps>=1&&steps<=1'000'000&&goal>=0,"invalid limit");
    auto start=Clock::now();
    Graph graph(n,late);
    cout<<"n="<<n<<" late="<<late<<" method="<<argv[3]<<" scale="<<S
        <<" pairs="<<graph.order.size()<<" seeds="<<graph.seeds.size()
        <<" edges="<<graph.edges.size()<<" graphSec="
        <<chrono::duration<double>(Clock::now()-start).count()<<endl;
    graph.run(argv[2],argv[3],steps,resume,goal);
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
