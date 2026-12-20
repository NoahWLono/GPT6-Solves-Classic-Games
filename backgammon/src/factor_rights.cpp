#include "factor_grid.hpp"
namespace factor {
template<class T>
void run(int n,bool late,bool plain,bool plan,const string &name,const string &file,
         int steps,int every,bool pair){
    auto t=Clock::now();
    Coupled<T> g(n,late,plain);
    if(plan)return;
    insist(steps>0&&every>=0,"length");
    g.init(file);
    for(int i=1;i<=steps;i++){
        if(i==steps&&pair&&name!="-")g.save(name+".prev");
        auto before=Clock::now();
        cerr<<"step="<<g.k+1;
        g.step();
        auto now=Clock::now();
        cerr<<" time="<<chrono::duration<double>(now-before).count()
            <<" total="<<chrono::duration<double>(now-t).count()<<endl;
        if(name!="-"&&(i==steps||(every&&g.k%every==0)))g.save(name+".last");
    }
}
}
int main(int argc,char **argv)try{
    using namespace factor;
    insist(argc>=4,"factor_rights N outBase steps [late] [plain] [wide] [from=FILE] [every=K] [pair] [plan]");
    string name=argv[2],file;
    int n=stoi(argv[1]),steps=stoi(argv[3]),every=0;
    bool late=false,plan=false,plain=false,wide=false,pair=false;
    for(int i=4;i<argc;i++){
        string s=argv[i];
        if(s=="late")late=true;
        else if(s=="plan")plan=true;
        else if(s=="plain")plain=true;
        else if(s=="wide")wide=true;
        else if(s=="pair")pair=true;
        else if(s.starts_with("from="))file=s.substr(5);
        else if(s.starts_with("every="))every=stoi(s.substr(6));
        else throw runtime_error("option");
    }
    if(wide)run<Size>(n,late,plain,plan,name,file,steps,every,pair);
    else run<U>(n,late,plain,plan,name,file,steps,every,pair);
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
