#pragma once
#include <array>
#include <cstdint>
#include <bit>
namespace independent {
using namespace std;
struct Men {
    array<uint8_t,26> count{};
    uint32_t used=0; int slots=0;
    void put(int p) {++count[p];if(p) used|=1u<<p;}
    void pop(int p) {if(!--count[p]) used&=~(1u<<p);}
    int far() const {return bit_width(used)-1;}
    int index() const {
        // Colexicographic stars and bars. Pad leading zeroes to the specified count.
        int id=0,slot=slots;
        for(uint32_t u=used;u;) {
            int p=bit_width(u)-1;
            u^=1u<<p;
            for(int j=0;j<count[p];++j) {
                id+=slot==3?p*(p+1)*(p+2)/6:slot==2?p*(p+1)/2:p;
                --slot;
            }
        }
        return id;
    }
};
}
