// Search for a short global comparison certificate for the two owned
// rights. A search failure is not evidence against uniqueness.
#include "contact_graph.hpp"
namespace {
using I=int64_t;
using Wide=__int128_t;
using Input=array<int32_t,8>;
using Cubeless=array<I,2>;
using Box=array<I,4>;
constexpr I S=1<<28;
constexpr I INF=I(1)<<43;
inline I floor36(I v){return v/36-(v%36<0);}
inline I ceil36(I v){return v/36+(v%36>0);}
inline I price(I v){return min(S,2*v);}
void need(bool ok,const char *why){if(!ok)throw runtime_error(why);}
template<class T>vector<T> load(const string& file,int size){
    vector<T> v(size);
    ifstream f(file,ios::binary);
    need(f.read((char*)v.data(),size*sizeof(T))&&f.peek()==EOF,"file");
    return v;
}
struct State{
    uint8_t choice[2][21];
    bool doubleNow;
};
struct Part:Moves{
    vector<State> fix;
    // The input is a narrow sub-invariant, super-invariant pair.
    void select(const vector<Input>& v){
        auto p=packed.data();
        for(int id:states){
            State s{};
            Box sums{};
            int z=0;
            for(int w:weights){
                auto x=*p;
                int m=x>>24;
                int a=x&mask;
                for(int r=0;r<2;r++){
                    int col=2-2*r,j=a;
                    I low=v[a][col];
                    for(int k=1;k<m;k++){
                        int y=p[k];
                        if(v[y][col+1]<v[j][col+1]){
                            s.choice[r][z]=k;
                            j=y;
                        }
                        low=min<I>(low,v[y][col]);
                    }
                    sums[2*r]-=I(w)*v[j][col+1];
                    sums[2*r+1]-=w*low;
                }
                p+=m;z++;
            }
            auto x=v[id];
            // Using a stored bound on A at the current state, instead of
            // another unrounded roll expectation, gives a triangular test.
            s.doubleNow=price(x[0])*36>sums[2];
            sums[2]=max(sums[2],price(x[0])*36);
            sums[3]=max(sums[3],price(x[1])*36);
            for(int r=0;r<4;r+=2)
                need(I(x[r])*36<=sums[r]&&sums[r+1]<=I(x[r+1])*36&&x[r]<=x[r+1],"barrier");
            fix.push_back(s);
        }
    }
    template<bool freeze>
    I run(const Input* v,const Box* old,Box* next,I& peak)const{
        auto p=packed.data();
        size_t state=0;
        I change=0;
        for(int id:states){
            const State& s=fix[state++];
            Box sums{};
            int z=0;
            for(int w:weights){
                auto x=*p;
                int m=x>>24;
                int a=x&mask;
                Box y=old[a];
                for(int k=1;k<m;k++){
                    auto& q=old[p[k]];
                    y[0]=min(y[0],q[0]);y[2]=min(y[2],q[2]);
                    if(!freeze){y[1]=min(y[1],q[1]);y[3]=min(y[3],q[3]);}
                }
                if(freeze){
                    y[3]=old[p[s.choice[0][z]]&mask][3];
                    y[1]=old[p[s.choice[1][z]]&mask][1];
                }
                for(int k=0;k<4;k++)sums[k]-=w*y[3-k];
                p+=m;z++;
            }
            Box box={floor36(sums[0]),ceil36(sums[1]),floor36(sums[2]),ceil36(sums[3])};
            if(freeze){
                const auto& a=v[id];
                box[0]--;box[1]++;
                box[2]=(s.doubleNow?price(box[0]):box[2])-1;
                I offer=price(box[1]);
                if(a[3]<S&&2*box[1]>S){
                    // Worst secant from U_B occurs where the
                    // inclined offer hits the pass ceiling.
                    Wide t=Wide(2)*(S-a[3])*(box[1]-a[1]);
                    I d=S-2LL*a[1];
                    offer=a[3]+I((t+d-1)/d);
                }
                box[3]=max(box[3],offer)+1;
            }else{
                box[2]=max(box[2],price(box[0]));
                box[3]=max(box[3],price(box[1]));
            }
            for(int k=0;k<4;k++){
                I dir=(k%2?1:-1)*(freeze?1:-1);
                I diff=max<I>(0,(box[k]-old[id][k])*dir);
                change=max(change,diff);
                next[id][k]=old[id][k]+dir*diff;
                peak=max(peak,abs(next[id][k]-v[id][k]));
            }
        }
        return change;
    }
};
}
int main(int argc,char** argv)try{
    need(argc==6||argc==7,"corridor N live.raw contact.raw|- preliminary steps [witness]");
    Boards g(stoi(argv[1]));
    int n=g.N*g.N,pre=stoi(argv[4]),steps=stoi(argv[5]);
    need(0<=pre&&pre<=1000&&0<steps&&steps<=1000,"steps");
    auto v=load<Input>(argv[2],n);
    vector<Box> old(n,{-3*S,3*S,-3*S,3*S}),next=old;
    for(int j=0;j<=2;j++)for(int k=0;k<4;k++)next[j][k]=old[j][k]=v[j][k];
    vector<Part> graph(g.N);
    #pragma omp parallel for schedule(dynamic,2)
    for(int i=1;i<g.N;i++){
        graph[i].build(g,i);
        graph[i].select(v);
    }
    if(string(argv[3])!="-"){
        auto e=load<Cubeless>(argv[3],n);
        for(auto& p:graph)for(int id:p.states){
            auto [l,u]=e[id];
            I a=l/S-(l%S<0),b=u/S+(u%S>0);
            old[id]={max(-3*S,a-S/2),b,a,min(3*S,b+S/2)};
        }
    }
    for(int t=0;t<pre;t++){
        I peak=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:peak)
        for(int i=1;i<g.N;i++)graph[i].run<false>(v.data(),old.data(),next.data(),peak);
        old.swap(next);
    }
    for(auto& p:graph)for(int id:p.states)for(int k=0;k<4;k++){
        I sign=k%2?1:-1;
        old[id][k]=v[id][k]+sign*max<I>(1,sign*(old[id][k]-v[id][k]));
    }
    cout<<"n="<<g.n<<" input="<<argv[2]<<" base="<<argv[3]<<" initial="<<pre;
    for(int t=1;t<=steps;t++){
        I peak=0,change=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:change,peak)
        for(int i=1;i<g.N;i++)
            change=max(change,graph[i].run<true>(v.data(),old.data(),next.data(),peak));
        old.swap(next);
        if(!change||peak>INF||t==steps){
            cout<<" passes="<<t<<" peak="<<peak<<" residual="<<change<<endl;
            if(!change&&argc==7){
                ofstream out(argv[6],ios::binary);
                out.write((char*)old.data(),sizeof(Box)*n);out.close();
                need(bool(out),"write");
            }
            return change?2:0;
        }
    }
    return 1;
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
