// Check every residual prime-to-15 tuple on the streamed affine lines.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using I = std::int64_t;
using Point = std::array<I, 6>;
using Input = std::int32_t;
I rem(I a, I b) {
    a %= b;
    return a < 0 ? a + b : a;
}
bool prime(I n) {
    if (n < 2)
        return false;
    for (I j = 2; j <= n / j; ++j)
        if (n % j == 0)
            return false;
    return true;
}
std::vector<I> factors(I n) {
    std::vector<I> v;
    for (I j = 2; j <= n / j; ++j)
        if (n % j == 0) {
            v.push_back(j);
            while (n % j == 0)
                n /= j;
        }
    if (n > 1)
        v.push_back(n);
    return v;
}
bool known(I n) {
    static std::map<I, bool> memo;
    auto it = memo.find(n);
    if (it != memo.end())
        return it->second;
    auto f = factors(n);
    bool result = (n <= 13 * 31 && std::gcd<I>(n, 30) == 1) ||
                  f.size() <= 1 || f[0] >= 17 ||
                  std::count_if(f.begin(), f.end(), [](I p) { return p <= 100; }) <= 1;
    memo[n] = result;
    return result;
}
I power(I v, I e, I p) {
    I r = 1;
    for (; e; e /= 2) {
        if (e % 2)
            r = r * v % p;
        v = v * v % p;
    }
    return r;
}
struct Field {
    I p;
    std::vector<I> roots;
};
const Field &field(I n, int round) {
    static std::map<std::pair<I, int>, Field> memo;
    std::pair<I, int> key = {n, round};
    auto it = memo.find(key);
    if (it != memo.end())
        return it->second;
    I start = round ? 1250000000 : 1000000000;
    I p = (start / n) * n + 1;
    while (p <= start || !prime(p))
        p += n;
    if (p >= 2000000000)
        throw std::runtime_error("field arithmetic bound");
    auto prime_factors = factors(n);
    I root = 0;
    for (I x = 2; !root; ++x) {
        I candidate = power(x, (p - 1) / n, p);
        if (power(candidate, n, p) == 1 &&
            std::all_of(prime_factors.begin(), prime_factors.end(),
                        [&](I q) { return power(candidate, n / q, p) != 1; }))
            root = candidate;
    }
    Field f{p, std::vector<I>(n, 1)};
    for (I i = 1; i < n; ++i)
        f.roots[i] = f.roots[i - 1] * root % p;
    return memo.emplace(key, std::move(f)).first->second;
}
bool known_or_degenerate_triple(const Point &v, I n) {
    std::array<I, 3> x = {0, v[0], v[1]}, y = {v[2], v[3], v[4]}, r{};
    I s = v[5];
    bool eq = true;
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3;
        if (x[i] == y[i] || rem(x[i] - y[i] - s, n) == 0 || x[i] == x[j] || y[i] == y[j])
            return true;
        r[i] = rem(2 * x[i] - 2 * y[i] - s, n);
        if (rem(3 * x[i], n) || rem(x[i] + y[i] - y[0], n))
            eq = false;
    }
    if (eq || (!r[0] && !r[1] && !r[2]))
        return true;
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3, k = (i + 2) % 3;
        if (!r[i] && rem(x[j] + x[k] - 2 * x[i], n) == 0 && rem(y[j] + y[k] + s - 2 * x[i], n) == 0)
            return true;
    }
    return false;
}
bool zero(const Point &v, I n, int round) {
    auto &f = field(n, round);
    I p = f.p;
    auto z = [&](I j) { return f.roots[rem(j, n)]; };
    std::array<std::array<I, 3>, 3> row;
    for (int i = 0; i < 3; ++i) {
        I x = i ? v[i - 1] : 0, y = v[2 + i], t = y + v[5];
        row[i] = {rem(2 * z(-x) - z(-y) - z(-t), p), rem(z(y) + z(t) - 2 * z(x), p),
                  rem(z(x - y) + z(x - t) - z(y - x) - z(t - x), p)};
    }
    I val = 0;
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3, k = (i + 2) % 3;
        I minor = rem(row[1][j] * row[2][k] - row[1][k] * row[2][j], p);
        val = rem(val + row[0][i] * minor, p);
    }
    return val == 0;
}
template <size_t N> bool record(std::ifstream &input, std::array<Input, N> &v) {
    std::array<unsigned char, 4 * N> bytes{};
    input.read(reinterpret_cast<char *>(bytes.data()), bytes.size());
    if (input.gcount() == 0 && input.eof())
        return false;
    if (input.gcount() != I(bytes.size()))
        throw std::runtime_error("short record");
    for (size_t i = 0; i < N; ++i) {
        I x = 0;
        for (int j = 0; j < 4; ++j)
            x |= I(bytes[4 * i + j]) << (8 * j);
        if (x >= (I{1} << 31))
            x -= I{1} << 32;
        v[i] = static_cast<Input>(x);
    }
    return true;
}
struct Choice {
    I cost, n, u, order, from_a, from_b;
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    std::ifstream params(argv[1], std::ios::binary), lines(argv[2], std::ios::binary);
    if (!params || !lines)
        throw std::runtime_error("missing input");
    std::map<I, std::vector<Choice>> choices;
    std::array<Input, 4> s;
    while (record(params, s)) {
        I d = s[0], n = s[2], u = s[3], l = std::lcm(d, n);
        if (std::gcd(n, u) != 1 || d < 1 || s[1] < 1)
            throw std::logic_error("invalid parameters");
        choices[d].push_back({s[1], n, u, l, l / d, l / n * u});
    }
    for (auto &kv : choices)
        std::sort(kv.second.begin(), kv.second.end(),
                  [](auto &a, auto &b) { return a.cost < b.cost; });
    std::array<Input, 14> line;
    I count = 0, tested = 0, large = 0;
    while (record(lines, line)) {
        ++count;
        I d = line[0], span = line[1];
        for (auto c : choices.at(d)) {
            if (c.cost > span)
                break;
            if (std::gcd(line[13], c.n / std::gcd(c.n, d)) != 1)
                continue;
            Point v;
            I common = c.order;
            for (int j = 0; j < 6; ++j) {
                v[j] = rem(c.from_a * line[2 + j] + c.from_b * line[8 + j], c.order);
                common = std::gcd(common, v[j]);
            }
            I n = c.order / common;
            if (std::gcd(v[5] / common, n) != 1 || known(n))
                continue;
            for (I &x : v)
                x /= common;
            if (known_or_degenerate_triple(v, n))
                continue;
            ++tested;
            large = std::max(large, n);
            if (zero(v, n, 0) && zero(v, n, 1)) {
                std::cerr << "possible exceptional tuple " << n;
                for (I x : v)
                    std::cerr << ' ' << x;
                std::cerr << '\n';
                return 2;
            }
        }
    }
    std::cout << "verified lines " << count << " residual tuples " << tested << " maximum order "
              << large << "\n";
}
