// Independent modular-linear-algebra check of the prime-order cases.
// Directions are kept in reduced row echelon form over the prime field.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Row = std::array<int, 6>;
using Space = std::vector<Row>;
using Poly = std::map<Row, int>;
using std::vector;

Row sum(Row a, const Row &b, int scale = 1) {
    for (int k = 0; k < 6; ++k)
        a[k] += scale * b[k];
    return a;
}

Poly monomial(const Row &a) { return {{a, 1}}; }

Poly plus(Poly a, const Poly &b, int scale = 1) {
    for (auto &[e, c] : b)
        a[e] += scale * c;
    return a;
}

Poly times(const Poly &a, const Poly &b) {
    Poly out;
    for (auto &[e, c] : a)
        for (auto &[f, h] : b)
            out[sum(e, f)] += c * h;
    return out;
}

using Triple = std::array<Poly, 3>;
Triple cross(const Triple &a, const Triple &b) {
    Triple c;
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3, k = (i + 2) % 3;
        c[i] = plus(times(a[j], b[k]), times(a[k], b[j]), -1);
    }
    return c;
}

struct Audit {
    int p;
    Row zero{}, s{};
    std::array<Row, 3> x{}, y{};
    std::array<Row, 6> offsets{};
    vector<Space> excluded;
    Poly determinant;
    std::set<Space> visited;
    unsigned initial = 0, tests = 0;
    vector<int> inverse;
    int mod(int v) const {
        v %= p;
        return v < 0 ? v + p : v;
    }
    int eval(const Row &a, const Row &b) const {
        int v = 0;
        for (int i = 0; i < 6; ++i)
            v += a[i] * b[i];
        return mod(v);
    }
    Space echelon(Space rows) const {
        int rank = 0;
        for (int col = 0; col < 6 && rank < int(rows.size()); ++col) {
            int k = rank;
            while (k < int(rows.size()) && rows[k][col] == 0)
                ++k;
            if (k == int(rows.size()))
                continue;
            std::swap(rows[k], rows[rank]);
            int inv = inverse.at(rows[rank][col]);
            for (int &u : rows[rank])
                u = mod(u * inv);
            for (int i = 0; i < int(rows.size()); ++i)
                if (i != rank) {
                    int v = rows[i][col];
                    if (v)
                        for (int j = 0; j < 6; ++j)
                            rows[i][j] = mod(rows[i][j] - v * rows[rank][j]);
                }
            ++rank;
        }
        rows.resize(rank);
        return rows;
    }
    Space impose(const Space &b, const Row &values) const {
        int pivot = 0, d = int(b.size());
        while (pivot < d && values[pivot] == 0)
            ++pivot;
        if (pivot == d)
            return b;
        Space result;
        for (int i = 0; i < d; ++i)
            if (i != pivot) {
                Row r = b[i];
                int m = mod(values[i] * inverse.at(values[pivot]));
                for (int j = 0; j < 6; ++j)
                    r[j] = mod(r[j] - m * b[pivot][j]);
                result.push_back(r);
            }
        return echelon(result);
    }
    Row project(const Row &w, const Space &b) const {
        Row v{};
        for (size_t j = 0; j < b.size(); ++j)
            v[j] = eval(w, b[j]);
        return v;
    }
    void classify_flat_points(const Space &b, size_t index, Row v) const {
        if (index == b.size()) {
            for (const auto &group : excluded) {
                if (std::all_of(group.begin(), group.end(),
                                [&](const Row &w) { return eval(w, v) == 0; }))
                    return;
            }
            throw std::runtime_error("unclassified prime-order tuple");
        }
        for (int t = 0; t < p; ++t) {
            classify_flat_points(b, index + 1, v);
            for (int k = 0; k < 6; ++k)
                v[k] = mod(v[k] + b[index][k]);
        }
    }
    void check(const Space &b) {
        if (!visited.insert(b).second)
            return;
        for (const auto &group : excluded)
            if (std::all_of(group.begin(), group.end(),
                            [&](const Row &w) { return project(w, b) == zero; }))
                return;
        Poly restricted;
        for (auto &[term, c] : determinant)
            restricted[project(term, b)] += c;
        Space positive, negative;
        for (auto &[word, c] : restricted) {
            if (c > 0)
                positive.push_back(word);
            if (c < 0)
                negative.push_back(word);
        }
        if (positive.empty() || negative.empty()) {
            if (positive.size() != negative.size())
                throw std::logic_error("nonzero augmentation");
            classify_flat_points(b, 0, zero);
            return;
        }
        if (b.size() == 1) {
            ++tests;
            return;
        }
        if (positive.size() > negative.size())
            positive.swap(negative);
        const Row &seed = negative.front();
        for (const Row &opponent : positive) {
            Row eq = sum(seed, opponent, -1);
            for (int &i : eq)
                i = mod(i);
            check(impose(b, eq));
        }
    }
    void match(unsigned mask, const Space &b) {
        if (mask == 0) {
            ++initial;
            check(b);
            return;
        }
        int i = 0;
        while (!(mask & (1u << i)))
            ++i;
        for (int j = i + 1; j < 6; ++j)
            if (mask & (1u << j)) {
                unsigned next = mask ^ (1u << i) ^ (1u << j);
                Row eq = sum(offsets[i], offsets[j], -1);
                match(next, impose(b, project(eq, b)));
                eq = sum(sum(offsets[i], offsets[j]), s, -1);
                match(next, impose(b, project(eq, b)));
            }
    }
    explicit Audit(int prime) : p(prime), inverse(prime) {
        if (p < 3 || p > 3000 || p % 2 == 0)
            throw std::invalid_argument("expected odd prime <=3000");
        for (int i = 2; i * i <= p; ++i)
            if (p % i == 0)
                throw std::invalid_argument("expected prime");
        inverse[1] = 1;
        for (int i = 2; i < p; ++i)
            inverse[i] = mod(-(p / i) * inverse[p % i]);
        Space full(6);
        for (int i = 0; i < 6; ++i)
            full[i][i] = 1;
        x[1] = full[0];
        x[2] = full[1];
        s = full[5];
        std::array<Triple, 3> lines;
        Space radial;
        excluded.push_back({s});
        for (int i = 0; i < 3; ++i) {
            y[i] = full[i + 2];
            Row z = sum(y[i], s);
            Triple v = {monomial(x[i]), monomial(sum(zero, x[i], -1)), monomial(zero)};
            Triple m = {plus(monomial(y[i]), monomial(z)),
                        plus(monomial(sum(zero, y[i], -1)), monomial(sum(zero, z, -1))),
                        {{zero, 2}}};
            lines[i] = cross(v, m);
            excluded.push_back({sum(x[i], y[i], -1)});
            excluded.push_back({sum(x[i], z, -1)});
            Row difference = sum(x[i], y[i], -1);
            radial.push_back(sum(sum(difference, difference), s, -1));
        }
        Triple pair = cross(lines[1], lines[2]);
        for (int i = 0; i < 3; ++i)
            determinant = plus(determinant, times(lines[0][i], pair[i]));
        for (auto it = determinant.begin(); it != determinant.end();)
            if (!it->second)
                it = determinant.erase(it);
            else
                ++it;
        excluded.push_back(radial);
        Space equilateral;
        int idx = 0;
        for (int i = 0; i < 3; ++i) {
            int j = (i + 1) % 3, k = (i + 2) % 3;
            excluded.push_back({sum(x[j], x[k], -1)});
            excluded.push_back({sum(y[j], y[k], -1)});
            excluded.push_back({radial[i], sum(sum(x[j], x[k]), x[i], -2),
                                sum(sum(sum(y[j], y[k]), s), x[i], -2)});
            if (i) {
                equilateral.push_back(sum(zero, x[i], 3));
                equilateral.push_back(sum(sum(x[i], y[i]), y[0], -1));
            }
            for (int t = 0; t < 3; ++t)
                if (t != i)
                    offsets[idx++] = sum(sum(x[i], y[t], 2), sum(sum(y[0], y[1]), y[2]), -1);
        }
        excluded.push_back(equilateral);
        if (determinant.size() != 144 || excluded.size() != 18)
            throw std::logic_error("coefficient construction");
        match(63, full);
        if (initial != 120)
            throw std::logic_error("missing pairing");
    }
};

int main(int argc, char **argv) {
    if (argc < 2)
        return EXIT_FAILURE;
    for (int i = 1; i < argc; ++i) {
        Audit a(std::stoi(argv[i]));
        std::cout << a.p << ' ' << a.initial << ' ' << a.visited.size() << ' ' << a.tests << '\n';
    }
}
