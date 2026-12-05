// Independent enumeration by later prime Q. The divisor search is not used.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

using I64 = std::int64_t;
using U64 = std::uint64_t;
using Wide = __int128_t;

class PrimeTable {
    std::vector<U64> composite;

public:
    explicit PrimeTable(I64 limit) : composite(limit / 128 + 1) {
        for (I64 i = 3; i * i <= limit; i += 2) {
            if (!prime(i)) continue;
            for (I64 j = i * i; j <= limit; j += 2 * i)
                composite[j / 128] |= U64(1) << ((j / 2) % 64);
        }
    }

    bool prime(I64 n) const {
        if (n < 3 || n % 2 == 0) return n == 2;
        return ((composite[n / 128] >> ((n / 2) % 64)) & 1) == 0;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::string_view arg(argv[1]);
    I64 limit;
    auto [end, ec] = std::from_chars(arg.data(), arg.data() + arg.size(), limit);
    if (ec != std::errc{} || end != arg.data() + arg.size() || limit < 3 || limit > 2000000000)
        return 2;

    PrimeTable table(limit);
    I64 q = 2, prime_count = 1, largest_gap = 0, hits = 0;
    for (I64 Q = 3; Q <= limit; Q += 2) {
        if (!table.prime(Q)) continue;
        I64 H = Q - q;
        largest_gap = std::max(largest_gap, H);
        for (I64 h = 1; h < H; h += (h == 1 ? 1 : 2)) {
            // Every possible p lies strictly within 2 of h*q/H.
            I64 lower = h * q / H - 1;
            I64 upper = (h * q + H - 1) / H + 1;
            for (I64 p = lower; p <= upper; ++p) {
                I64 P = p + h;
                if ((h == 1) != (p == 2) || P > q || !table.prime(p) || !table.prime(P))
                    continue;
                if (std::abs(H * p - h * q) >= 2 * H) continue;
                Wide p2 = Wide(p) * p, P2 = Wide(P) * P;
                Wide q2 = Wide(q) * q, Q2 = Wide(Q) * Q;
                Wide denominator = (Q2 - q2) - (P2 - p2);
                Wide numerator = P2 * q2 - Q2 * p2;
                if (denominator <= 0 || numerator <= -2 * p * denominator ||
                    numerator > 2 * p * denominator || numerator % denominator != 0) continue;
                bool consecutive = true;
                for (I64 interior = p + 1; interior < P; ++interior) {
                    if (table.prime(interior)) {
                        consecutive = false;
                        break;
                    }
                }
                if (!consecutive) continue;
                ++hits;
                std::cout << "hit " << p << ' ' << P << ' ' << q << ' ' << Q << ' '
                          << I64(numerator / denominator) << '\n';
            }
        }
        q = Q;
        ++prime_count;
    }
    std::cout << "upper endpoint, primes, largest gap, hits: " << limit << ' ' << prime_count
              << ' ' << largest_gap << ' ' << hits << '\n';
}
