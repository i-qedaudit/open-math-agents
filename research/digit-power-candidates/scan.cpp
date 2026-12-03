// Counts length-compatible powers and those surviving the residue test for OEIS A113010.
// Every comparison uses outward-rounded intervals, with an exact integer fallback.
#include <mpfr.h>
#include <gmp.h>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

class RealBound {
public:
    mpfr_t value;
    RealBound() { mpfr_init2(value, 96); }
    ~RealBound() { mpfr_clear(value); }
    RealBound(const RealBound&) = delete;
    RealBound& operator=(const RealBound&) = delete;
};

struct LogBounds {
    RealBound lo, hi;
    void set(unsigned long n) {
        mpfr_set_ui(lo.value, n, MPFR_RNDN);
        mpfr_log10(hi.value, lo.value, MPFR_RNDU);
        mpfr_log10(lo.value, lo.value, MPFR_RNDD);
    }
};

unsigned exact_leading(unsigned long d, unsigned long s) {
    mpz_t p;
    mpz_init(p);
    mpz_ui_pow_ui(p, d, s);
    std::vector<char> buffer(mpz_sizeinbase(p, 10) + 2);
    mpz_get_str(buffer.data(), 10, p);
    mpz_clear(p);
    const std::string digits(buffer.data());
    return digits.size() == d ? static_cast<unsigned>(digits.front() - '0') : 0U;
}

unsigned mod9(unsigned long d, unsigned long s) {
    unsigned a = d % 9, result = 1;
    while (s) {
        if (s & 1) result = (result * a) % 9;
        a = (a * a) % 9;
        s >>= 1;
    }
    return result;
}

int main(int argc, char** argv) {
    const unsigned long cutoff = argc == 2 ? std::stoul(argv[1]) : 1000000;
    if (cutoff < 10 || cutoff > 100000000)
        throw std::invalid_argument("cutoff must be between 10 and 100 million");
    std::array<LogBounds,11> threshold;
    for (unsigned j = 1; j <= 10; ++j) threshold[j].set(j);
    LogBounds logd;
    RealBound bound, lower, upper;
    std::array<unsigned long,10> leading{}, trailing_zero_leading{};
    unsigned long all = 0, passed = 0, fallback = 0;

    for (unsigned long d = 10; d <= cutoff; ++d) {
        logd.set(d);
        mpfr_ui_div(bound.value, d - 1, logd.hi.value, MPFR_RNDD);
        const unsigned long from = mpfr_get_ui(bound.value, MPFR_RNDU);
        mpfr_ui_div(bound.value, d, logd.lo.value, MPFR_RNDU);
        const unsigned long through = mpfr_get_ui(bound.value, MPFR_RNDD);
        unsigned matched = 0;
        for (unsigned long s = from; s <= through; ++s) {
            mpfr_mul_ui(lower.value, logd.lo.value, s, MPFR_RNDD);
            mpfr_sub_ui(lower.value, lower.value, d-1, MPFR_RNDD);
            mpfr_mul_ui(upper.value, logd.hi.value, s, MPFR_RNDU);
            mpfr_sub_ui(upper.value, upper.value, d-1, MPFR_RNDU);
            if (mpfr_cmp_ui(upper.value,0) < 0 || mpfr_cmp_ui(lower.value,1) >= 0) continue;
            unsigned first = 0;
            for (unsigned j = 1; j <= 9; ++j) {
                if (mpfr_cmp(lower.value,threshold[j].hi.value) >= 0 &&
                    mpfr_cmp(upper.value,threshold[j+1].lo.value) < 0) {
                    first = j;
                    break;
                }
            }
            if (!first) {
                ++fallback;
                first = exact_leading(d,s);
            }
            if (!first) continue;
            ++all;
            ++matched;
            if (mod9(d,s) == s%9) {
                ++passed;
                ++leading[first];
                if (d % 10 == 0) ++trailing_zero_leading[first];
            }
        }
        if (matched > 1) throw std::logic_error("unexpected length collision");
        if (d==1000 || d==10000 || d==100000 || d==1000000 || d==cutoff) {
            std::cout << "{\"cutoff\":" << d << ",\"length_only\":" << all
                      << ",\"length_and_mod9\":" << passed << ",\"leading\":[";
            for (unsigned j=1;j<=9;++j) std::cout << (j==1 ? "" : ",") << leading[j];
            std::cout << "],\"trailing_zero_leading\":[";
            for (unsigned j=1;j<=9;++j) std::cout << (j==1 ? "" : ",") << trailing_zero_leading[j];
            std::cout << "],\"exact_fallbacks\":" << fallback << "}\n" << std::flush;
        }
    }
}
