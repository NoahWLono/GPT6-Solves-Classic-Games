#include "bear.hpp"
#include <string>

using namespace bg;

// Unsigned, little limbs, checked arithmetic. Enough for 36^90 times small factors.
struct Number {
    std::array<uint64_t,8> w{};
    bool operator<(const Number &b) const {
        for (int i=7;i>=0;--i) if (w[i]!=b.w[i]) return w[i]<b.w[i];
        return false;
    }
    Number& add(const Number &b, unsigned mult=1) {
        __uint128_t carry=0;
        for (int i=0;i<8;++i) {
            carry+=w[i]+__uint128_t(b.w[i])*mult;
            w[i]=uint64_t(carry);
            carry>>=64;
        }
        if (carry) throw std::overflow_error("add");
        return *this;
    }
    Number minus(const Number &b) const {
        Number t;
        uint64_t debt=0;
        for (int i=0;i<8;++i) {
            __uint128_t x=__uint128_t(w[i])-b.w[i]-debt;
            t.w[i]=uint64_t(x);
            debt=x>>127;
        }
        if (debt) throw std::underflow_error("subtract");
        return t;
    }
    Number avg() const {
        Number t;
        __uint128_t r=0;
        for (int i=7;i>=0;--i) {
            r=(r<<64)+w[i];
            t.w[i]=r/36;
            r%=36;
        }
        if (r) throw std::logic_error("inexact division");
        return t;
    }
    std::string hex() const {
        std::string s;
        for (int i=7;i>=0;--i) for (int k=60;k>=0;k-=4) {
            int d=(w[i]>>k)&15;
            if (d || !s.empty()) s+="0123456789abcdef"[d];
        }
        return s.empty() ? "0" : s;
    }
};

static void solve(const Graph &g,bool pairGame) {
    int n=g.boards.size(), exponent=g.height*(pairGame?2:1);
    Number scale{{1}};
    for (int h=0;h<exponent;++h) scale.add(scale,35);
    std::cout<<(pairGame?"win":"time")<<" "<<g.n<<" "<<n<<" "<<exponent<<"\n";
    std::vector<Number> v(pairGame?size_t(n)*n:n);
    auto row=[&](int a,int b) {
        Number total;
        std::array<Id,21> policy;
        for (int r=0;r<21;++r) {
            auto &dest=g.next[a][r];
            auto value=[&](Id c)->const Number& {
                // c=0 in a pair means the next roller loses immediately.
                return v[pairGame?(c?b*n+c:0):c];
            };
            Id best=dest[0];
            for (Id c:dest) if (value(c)<value(best)) best=c;
            policy[r]=best;
            total.add(value(best),weight(r));
        }
        Number result=pairGame?scale.minus(total.avg()):total.avg().add(scale);
        v[pairGame?a*n+b:a]=result;
        std::cout<<a<<' '<<b<<' '<<result.hex();
        for (Id c:policy) std::cout<<' '<<c;
        std::cout<<'\n';
    };
    for (int a=1;a<n;++a) {
        if (!pairGame) {row(a,0);continue;}
        for (int b=1;b<a;++b) row(a,b);
        for (int b=1;b<=a;++b) row(b,a);
    }
}

int main(int argc,char **argv) try {
    std::ios::sync_with_stdio(false);
    if (argc!=3) throw std::invalid_argument("exact time|win|graph N");
    std::string mode=argv[1];
    int n=std::stoi(argv[2]);
    if (mode=="win" && n>8) throw std::invalid_argument("use bounds for n>8");
    Graph g(n);
    if (mode=="graph") {
        for (size_t i=1;i<g.boards.size();++i) {
            std::cout<<g.boards[i];
            for (auto &v:g.next[i]) {
                std::cout<<' '<<v.size();
                for (Id c:v) std::cout<<' '<<c;
            }
            std::cout<<'\n';
        }
    } else if (mode=="time" || mode=="win") solve(g, mode=="win");
    else throw std::invalid_argument("mode");
    std::cout.flush();
    return !std::cout;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
