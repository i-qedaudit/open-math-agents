// Independent enumeration by the three horizontal rows of a half-turn grid.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

using Mask = std::uint64_t;

Mask bits(int length) { return (Mask(1) << length) - 1; }

Mask reflect(Mask row, int n) {
    Mask result = 0;
    for (int j = 0; j < n; ++j) result = 2 * result + ((row >> j) & 1);
    return result;
}

template<class Emit>
void rows(int n, Mask required, Mask allowed, int runs, int first, Mask chosen, const Emit& emit) {
    if (runs == 0) {
        if ((chosen & required) == required) emit(chosen);
        return;
    }
    int last = n - (4 * runs - 1);
    for (int start = first; start <= last; ++start) {
        if ((required & bits(start) & ~chosen) != 0) break;
        Mask span = Mask(3) << start;
        for (int end = start + 2; end < n - 4 * (runs - 1); ++end) {
            span |= Mask(1) << end;
            if ((span & ~allowed) != 0) break;
            if ((required & (Mask(1) << (end + 1))) == 0)
                rows(n, required, allowed, runs - 1, end + 2, chosen | span, emit);
        }
    }
}

std::map<int, std::uint64_t> enumerate(int n, int lower, int& best) {
    Mask all = bits(n);
    int cap = (n + 1) / 4;
    std::map<int, std::uint64_t> result;
    best = lower - 1;
    for (int c = 0; c <= cap; ++c) {
        if (n + 2 * (c + 2 * cap) < lower) continue;
        rows(n, 0, all, c, 0, 0, [&](Mask center) {
            Mask opposite = reflect(center, n);
            Mask used = center | opposite;
            int down = std::popcount(used);
            if (!used || bits(down) << std::countr_zero(used) != used) return;
            Mask topOnly = center & ~opposite, bottomOnly = opposite & ~center;
            if (((topOnly << 1) | (topOnly >> 1)) & bottomOnly) return;
            Mask both = center & opposite;
            for (int b = 0; b <= cap; ++b) {
                if (down + 2 * (c + b + cap) < std::max(lower, best)) continue;
                rows(n, topOnly, center, b, 0, 0, [&](Mask inner) {
                    if (both & ~(inner | reflect(inner, n))) return;
                    for (int a = 0; a <= cap; ++a) {
                        int score = down + 2 * (a + b + c);
                        if (score < std::max(lower, best)) continue;
                        rows(n, topOnly, inner, a, 0, 0, [&](Mask outer) {
                            if (score > best) { result.clear(); best = score; }
                            int black = 6*n - 2*(std::popcount(center) + std::popcount(inner) + std::popcount(outer));
                            ++result[black];
                        });
                    }
                });
            }
        });
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int n = std::atoi(argv[1]), lower = std::atoi(argv[2]), best;
    if (n < 3 || n > 58 || lower <= 0) return 2;
    auto histogram = enumerate(n, lower, best);
    std::cout << n << ' ' << best;
    for (auto [black, count] : histogram) std::cout << ' ' << black << '=' << count;
    std::cout << '\n';
    return histogram.empty();
}
