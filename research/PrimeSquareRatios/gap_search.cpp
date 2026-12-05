// Exhaustive search of the divisor identity for two odd prime gaps.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <tuple>
#include <cstdlib>
#include <utility>
#include <vector>

using U64 = std::uint64_t;
using I64 = std::int64_t;
using Wide = __int128_t;
using UWide = __uint128_t;

constexpr std::array<unsigned, 12> bases{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

U64 power_mod(U64 base, U64 exponent, U64 modulus) {
    U64 result = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) result = UWide(result) * base % modulus;
        base = UWide(base) * base % modulus;
        exponent /= 2;
    }
    return result;
}

// Sorenson and Webster, Strong pseudoprimes to twelve prime bases, Math. Comp. 86 (2017).
// Their lower bound on a simultaneous strong pseudoprime exceeds 2^64.
bool is_prime(U64 n) {
    if (n < 2) return false;
    for (auto prime : bases) {
        if (n % prime == 0) return n == prime;
    }
    U64 odd_part = n - 1;
    int twos = 0;
    while (odd_part % 2 == 0) {
        odd_part /= 2;
        ++twos;
    }
    for (auto base : bases) {
        U64 value = power_mod(base, odd_part, n);
        if (value == 1 || value == n - 1) continue;
        for (int step = 1; step < twos && value != n - 1; ++step)
            value = UWide(value) * value % n;
        if (value != n - 1) return false;
    }
    return true;
}

bool has_interior_prime(U64 start, int gap) {
    for (int step = 2; step < gap; step += 2)
        if (is_prime(start + step)) return true;
    return false;
}

int inverse_mod(int value, int modulus) {
    I64 a = value, b = modulus, x = 1, y = 0;
    while (b != 0) {
        I64 quotient = a / b;
        std::tie(a, b) = std::make_pair(b, a % b);
        std::tie(x, y) = std::make_pair(y, x - quotient * y);
    }
    if (a != 1) throw std::logic_error("noninvertible half gap");
    return (x % modulus + modulus) % modulus;
}

struct Counts {
    U64 triples = 0, candidates = 0, integral = 0, hits = 0;
};

class DivisorSearch {
    std::vector<int> smallest_prime, multiplicity, used_primes;
    std::vector<std::pair<int, int>> factors;
    int g = 0, u = 0, v = 0, C = 0, d = 0;
    U64 residue = 0;
    Counts counts;

    void add_factors(int value) {
        if (value <= 0 || std::size_t(value) >= smallest_prime.size())
            throw std::logic_error("factor outside sieve");
        while (value > 1) {
            int prime = smallest_prime[value];
            if (multiplicity[prime]++ == 0) used_primes.push_back(prime);
            value /= prime;
        }
    }

    void test_divisor(U64 divisor) {
        if (divisor % C != residue) return;
        Wide s = divisor;
        Wide ax = u * s + v * d, bx = v * s + u * d;
        if (ax % C != 0 || bx % C != 0) return;
        Wide a = ax / C, b = bx / C;
        Wide p = a - g * u, q = b - g * v;
        int h = 2 * g * u, H = 2 * g * v;
        if (p < 3 || p + h > q || p % 2 == 0 || q % 2 == 0) return;
        ++counts.candidates;
        // s divides uv|d|((gC)^2-d^2). Since |d|<2v and 2uC<=v^3,
        // the linear reconstruction gives q < g^2 v^6 <= 600^6.
        // Thus |d| a b < 2*600*(600^6+600)^2 < 2^127.
        if (q > Wide(600) * 600 * 600 * 600 * 600 * 600)
            throw std::logic_error("later endpoint exceeds its proven bound");
        Wide numerator = -Wide(d) * (a * b - Wide(g) * g * u * v);
        if (numerator % s != 0) return;
        Wide k = numerator / s;
        if (k <= -2 * p || k > 2 * p) return;
        ++counts.integral;
        if (!is_prime(p) || !is_prime(p + h) || !is_prime(q) || !is_prime(q + H)) return;
        if (has_interior_prime(p, h) || has_interior_prime(q, H)) return;
        Wide det = H * p - h * q;
        Wide denom = H * (2 * q + H) - h * (2 * p + h);
        if (k * denom != -det * (2 * p * q + h * q + H * p))
            throw std::logic_error("failed direct check");
        ++counts.hits;
        std::cout << "hit " << I64(p) << ' ' << I64(p + h) << ' '
                  << I64(q) << ' ' << I64(q + H) << ' ' << I64(k) << '\n';
    }

    void enumerate(std::size_t index, U64 value) {
        if (index == factors.size()) {
            test_divisor(value);
            return;
        }
        auto [prime, exponent] = factors[index];
        for (int power = 0; ; ++power) {
            enumerate(index + 1, value);
            if (power == exponent) break;
            if (value > std::numeric_limits<U64>::max() / prime)
                throw std::overflow_error("divisor exceeds 64 bits");
            value *= prime;
        }
    }

public:
    explicit DivisorSearch(int bound)
        : smallest_prime(bound * bound + 2 * bound + 2), multiplicity(smallest_prime.size()) {
        for (int prime = 2; prime < int(smallest_prime.size()); ++prime) {
            if (smallest_prime[prime] != 0) continue;
            for (int n = prime; n < int(smallest_prime.size()); n += prime)
                if (smallest_prime[n] == 0) smallest_prime[n] = prime;
        }
    }

    Counts run(int first, int last) {
        for (int second_half = first; second_half <= last; ++second_half) {
            for (int first_half = 1; first_half < second_half; ++first_half) {
                g = std::gcd(first_half, second_half);
                u = first_half / g;
                v = second_half / g;
                C = v * v - u * u;
                int inverse = inverse_mod(u, C);
                for (d = 1 - 2 * v; d < 2 * v; ++d) {
                    if (d == 0 || std::abs(d) >= g * C || std::gcd(std::abs(d), u * v) != 1)
                        continue;
                    ++counts.triples;
                    residue = ((-I64(v) * d * inverse) % C + C) % C;
                    for (int part : {u, v, std::abs(d), g * C - d, g * C + d})
                        add_factors(part);
                    factors.clear();
                    for (int prime : used_primes) {
                        factors.emplace_back(prime, multiplicity[prime]);
                        multiplicity[prime] = 0;
                    }
                    used_primes.clear();
                    enumerate(0, 1);
                }
            }
        }
        return counts;
    }
};

int half_gap(std::string_view text) {
    int value = 0;
    auto [end, ec] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (ec != std::errc{} || end != text.data() + text.size() || value < 2 || value > 600)
        throw std::invalid_argument("half gap must lie between 2 and 600");
    return value;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("usage: gap_search FIRST_HALF_GAP LAST_HALF_GAP");
        int first = half_gap(argv[1]), last = half_gap(argv[2]);
        if (last < first) throw std::invalid_argument("empty half-gap range");
        Counts c = DivisorSearch(last).run(first, last);
        std::cout << "range " << first << ' ' << last << ' ' << c.triples << ' '
                  << c.candidates << ' ' << c.integral << ' ' << c.hits << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
