// Independent finite-horizon security reconstruction. Read only the final
// candidate, after the sweeps. Dice order, traversal, packing, rounding and
// state representation differ from livecube.cpp.
#include "audit_turns.hpp"
#include <array>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using namespace independent;
using Row=array<int32_t,8>;
using I=int64_t;
constexpr I S=1<<28;
constexpr uint32_t slot=(1u<<24)-1;
static_assert(endian::native==endian::little && sizeof(Row)==32);
void ensure(bool b,const char *error){if(!b)throw runtime_error(error);}
struct Part {
    vector<int> positions;
    vector<uint32_t> list;
    void build(const vector<Men>& sides,int i) {
        Walker w{int(sides.size())};
        uint32_t forbidden=mirror(sides[i]);
        Men a=sides[i];
        for(int k=1;k<w.m;k++) if(!(sides[k].used&forbidden)) {
            Men b=sides[k];
            positions.push_back(i*w.m+k);
            for(int d=6;d>=1;--d) for(int e=d;e>=1;--e) {
                auto t=w.legal(a,b,d,e);
                sort(t.ends,t.ends+t.count);
                int n=unique(t.ends,t.ends+t.count)-t.ends;
                // Top bit unavailable in a signed shift. All metadata unsigned.
                list.push_back(uint32_t(t.ends[0])|(uint32_t(n)<<24)|(uint32_t(d!=e)<<31));
                for(int j=1;j<n;j++) list.push_back(t.ends[j]);
            }
        }
        list.shrink_to_fit();
    }
    int advance(const Row *prev,Row *out) const {
        auto p=list.data();
        int width=0;
        for(int i:positions) {
            I sum[8]{};
            for(int roll=0;roll<21;++roll) {
                auto first=*p;
                auto end=p+((first>>24)&127);
                I factor=1+(first>>31);
                Row opt=prev[first&slot];
                for(++p;p<end;++p) {
                    const auto &child=prev[*p];
                    #pragma omp simd
                    for(int k=0;k<8;++k) opt[k]=min(opt[k],child[k]);
                }
                #pragma omp simd
                for(int k=0;k<8;++k) sum[k]+=factor*opt[k];
            }
            // Exact integer floor and ceiling after negating perspective.
            // Add a multiple of 36 greater than any absolute numerator.
            constexpr I A=4*S;
            Row x;
            for(int j=0;j<8;j+=2) {
                int q=j<4?2-j:j;
                x[j]=int((36*A-sum[q+1])/36-A);
                x[j+1]=int((36*A-sum[q]+35)/36-A);
                if(j) {
                    x[j]=max(x[j],int(min<I>(S,2LL*x[0])));
                    x[j+1]=max(x[j+1],int(min<I>(S,2LL*x[1])));
                }
                ensure(prev[i][j]<=x[j] && x[j]<=x[j+1] && x[j+1]<=prev[i][j+1],"non-nested bound");
                width=max(width,x[j+1]-x[j]);
            }
            out[i]=x;
        }
        return width;
    }
};
int main(int argc,char **argv) try {
    if(argc<4)throw invalid_argument("cutoff N target|- rounds [single] [out=previous.raw]");
    const auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    auto all=sides(stoi(argv[1]));
    int m=int(all.size()),rounds=stoi(argv[3]);
    bool single=false;
    string save;
    for(int i=4;i<argc;i++) {
        string opt=argv[i];
        if(opt=="single")single=true;
        else if(opt.starts_with("out="))save=opt.substr(4);
        else throw invalid_argument("options");
    }
    ensure(rounds>0,"rounds");
    vector<Part> graph(m);
    int positions=0;
    size_t total=0;
    #pragma omp parallel for schedule(dynamic,2) reduction(+:positions,total)
    for(int i=1;i<m;i++) {
        graph[i].build(all,i);
        positions+=graph[i].positions.size();
        total+=graph[i].list.size();
    }
    vector<Row> prev(m*m);
    for(int t=0;t<3;t++)for(int k=0;k<8;k++)prev[t][k]=single||k>=6?-S:-(t+1)*S;
    for(const auto &part:graph)for(int i:part.positions)
        for(int k=0;k<8;k++) prev[i][k]=k%2?3*S:-3*S;
    auto out=prev;
    cout<<"positions="<<positions<<" actions="<<total<<" graphSeconds="<<elapsed()<<endl;
    for(int j=1;j<=rounds;j++) {
        int worst=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(max:worst)
        for(int i=1;i<m;i++) worst=max(worst,graph[i].advance(prev.data(),out.data()));
        prev.swap(out);
        if(j==1 || j%10==0 || j==rounds)
            cout<<"turns="<<j<<" width="<<worst<<"/"<<S<<" elapsed="<<elapsed()<<endl;
    }
    if(string(argv[2])!="-") {
        ifstream f(argv[2],ios::binary);
        vector<Row> row(m);
        for(int i=0;i<m;i++) {
            ensure(bool(f.read((char*)row.data(),m*sizeof(Row))),"short table");
            ensure(equal(row.begin(),row.end(),prev.begin()+m*i),"final table mismatch");
        }
        ensure(f.peek()==EOF,"trailing data");
        cout<<"entire final table matched"<<endl;
    }
    if(!save.empty()) {
        ofstream file(save,ios::binary);
        file.write((char*)out.data(),out.size()*sizeof(Row));
        file.close();
        ensure(bool(file),"save");
        cout<<"previous horizon="<<rounds-1<<" file="<<save<<endl;
    }
} catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
