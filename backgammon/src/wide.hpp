#pragma once
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>

// Unsigned, little limbs, checked arithmetic. Enough for 36^90 times small factors.
struct Number {
    std::array<uint64_t,8> w{};
    bool operator==(const Number&) const = default;
    bool operator<(const Number &b) const {
        for (int i=7;i>=0;--i) if (w[i]!=b.w[i]) return w[i]<b.w[i];
        return false;
    }
    Number& add(const Number &b, uint64_t mult=1) {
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
