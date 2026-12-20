#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace bg {
using Id = uint16_t;
using Board = uint32_t; // nibble i counts checkers on point i+1
using Edges = std::array<std::vector<Id>,21>;
constexpr int weight(int roll) {
    int lo = 1;
    while (roll >= 7-lo) roll -= 7-lo++;
    return roll == 0 ? 1 : 2;
}
inline int count(Board b, int p) {return (b >> (4*(p-1))) & 15;}
inline Board unit(int p) {return p ? 1u << (4*(p-1)) : 0;}
inline int active(Board b) {
    int n = 0;
    for (int p=1; p<=6; ++p) n += count(b,p);
    return n;
}
inline int pips(Board b) {
    int s = 0;
    for (int p=1; p<=6; ++p) s += p*count(b,p);
    return s;
}
struct Graph {
    int n;
    std::vector<Board> boards;
    std::vector<Edges> next;
    std::vector<int> depth;
    std::vector<int> men;
    int height = 0;
    uint64_t edges = 0;

    void enumerate(int p, int left, Board b) {
        if (p==0) { boards.push_back(b); return; }
        for (int k=0; k<=left; ++k) enumerate(p-1,left-k,b+unit(p)*k);
    }

    explicit Graph(int maxMen): n(maxMen) {
        if (n<1 || n>15) throw std::invalid_argument("expected 1..15");
        enumerate(6,n,0);
        std::sort(boards.begin(), boards.end(), [](Board a, Board b) {
            return std::pair(pips(a),a)<std::pair(pips(b),b);
        });
        int size = boards.size();
        if (size>65535) throw std::logic_error("id overflow");
        next.resize(size);
        depth.resize(size,0);
        std::unordered_map<Board,Id> index;
        std::vector<std::array<std::vector<Id>,7>> step(size);
        for (int i=0; i<size; ++i) {
            Board b = boards[i];
            men.push_back(active(b));
            index.emplace(b,i);
            int far = (std::bit_width(b)+3)/4;
            for (int d=1; d<=6; ++d) {
                auto &v = step[i][d];
                // Zero is absorbing in this endpoint computation only.
                if (far<d) v.push_back(index.at(b-unit(far)));
                for (int p=d; p<=far; ++p)
                    if (count(b,p)) v.push_back(index.at(b-unit(p)+unit(p-d)));
            }
        }
        std::vector<unsigned> stamp(size);
        unsigned token=0;
        for (int i=1; i<size; ++i) {
            int roll=0;
            for (int d=1; d<=6; ++d) for (int e=d; e<=6; ++e) {
                auto &v = next[i][roll++];
                ++token;
                auto add = [&](Id j) {
                    if (stamp[j]!=token) { stamp[j]=token; v.push_back(j); }
                };
                if (d==e) {
                    for (Id a:step[i][d]) for (Id b:step[a][d])
                        for (Id c:step[b][d]) for (Id j:step[c][d]) add(j);
                } else {
                    for (Id a:step[i][d]) for (Id j:step[a][e]) add(j);
                    for (Id a:step[i][e]) for (Id j:step[a][d]) add(j);
                }
                std::sort(v.begin(),v.end());
                if (v.empty() || v.back()>=i) throw std::logic_error("DAG");
                for (Id j:v) depth[i]=std::max(depth[i],depth[j]+1);
                edges+=v.size();
            }
            height=std::max(height,depth[i]);
        }
        std::cerr<<"boards="<<size<<" edges="<<edges<<" height="<<height<<'\n';
    }
};
} // namespace bg
