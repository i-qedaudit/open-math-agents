// Independent whole-column verifier for the height-13 induced-path formula.
// c++ -O3 -std=c++20 A360917_columns.cpp -o columns && ./columns
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key = std::uint64_t;
using Weights = std::vector<int>;
constexpr Key finished = std::numeric_limits<Key>::max();
constexpr int h = 13;
constexpr int full = (1 << h) - 1;
constexpr int absent = -1000000000;

struct Mask {
    int runs = 0;
    int internal;
    int near;
    int size;
    std::array<int, h> run{};
    explicit Mask(int bits) {
        size = std::popcount(static_cast<unsigned>(bits));
        near = (bits << 1) | (bits >> 1);
        internal = bits & (bits << 1) & (bits >> 1);
        for (int i = 0; i < h; ++i) {
            if (!(bits & (1 << i))) continue;
            if (i == 0 || !(bits & (1 << (i - 1)))) ++runs;
            run[i] = runs - 1;
        }
    }
};

struct Boundary {
    int occupied = 0, ports = 0, components = 0, mandatory = 0;
    std::array<int, h> port_set{}, label{};
    explicit Boundary(Key key) {
        for (int i = 0; i < h; ++i, key >>= 4) {
            const int symbol = key & 15;
            if (symbol) occupied |= 1 << i;
            if (symbol < 2) continue;
            const int index = symbol - 2;
            label[i] = index;
            ports |= 1 << i;
            port_set[index] |= 1 << i;
            components = std::max(components, index + 1);
        }
        for (int j = 0; j < components; ++j)
            if (std::has_single_bit(static_cast<unsigned>(port_set[j])))
                mandatory |= port_set[j];
    }
};

struct Partition {
    std::array<int, 2 * h> parent;
    explicit Partition(int n) {
        for (int i = 0; i < n; ++i) parent[i] = i;
    }
    int find(int i) {
        while (parent[i] != i) i = parent[i];
        return i;
    }
    bool join(int a, int b) {
        a = find(a);
        b = find(b);
        if (a == b) return false;
        parent[b] = a;
        return true;
    }
};

class Columns {
    std::vector<Mask> masks;
    std::unordered_map<Key, unsigned> index;
    std::vector<Key> keys;
    std::vector<std::uint32_t> edges;
    std::vector<std::size_t> offsets;
    std::vector<bool> accept;

    unsigned intern(Key key) {
        const auto [it, inserted] = index.try_emplace(key, static_cast<unsigned>(keys.size()));
        if (inserted) keys.push_back(key);
        return it->second;
    }
    void edge(Key target, unsigned weight) {
        const unsigned id = intern(target);
        if (id >= (1u << 28)) throw std::runtime_error("state index out of range");
        edges.push_back((id << 4) + weight);
    }
    void extend(const Boundary& old, int bits) {
        if (bits == 0) {
            if (old.components == 0) edge(0, 0);
            if (old.components == 1) edge(finished, 0);
            return;
        }
        const Mask& shape = masks[bits];
        const int contacts = old.occupied & bits;
        if (contacts & shape.internal) return;
        const int expected = old.components + shape.runs - masks[contacts].size;
        if (expected < 1) return;
        const int ports = bits & ~(shape.internal | (contacts & shape.near));
        if (2 * expected > masks[ports].size + 2) return;
        for (int j = 0; j < old.components; ++j)
            if ((contacts & old.port_set[j]) == 0) return;

        Partition partition(old.components + shape.runs);
        for (unsigned pending = contacts; pending; pending &= pending - 1) {
            const int i = std::countr_zero(pending);
            if (!partition.join(old.label[i], old.components + shape.run[i])) return;
        }

        std::array<unsigned, 2 * h> name{};
        unsigned count = 0;
        Key result = 0;
        for (unsigned pending = bits; pending; pending &= pending - 1) {
            const int i = std::countr_zero(pending);
            unsigned symbol = 1;
            if (ports & (1 << i)) {
                const int root = partition.find(old.components + shape.run[i]);
                if (name[root] == 0) name[root] = ++count;
                symbol = name[root] + 1;
            }
            result |= Key(symbol) << (4 * i);
        }
        if (static_cast<int>(count) == expected) edge(result, shape.size);
        else if (expected == 1) edge(finished, shape.size);
    }
    Weights advance(const Weights& previous) const {
        // Forward DP: record the best accumulated area ending at each boundary.
        Weights next(keys.size(), absent);
        for (std::size_t i = 0; i < keys.size(); ++i) {
            if (previous[i] == absent) continue;
            for (std::size_t j = offsets[i]; j < offsets[i + 1]; ++j) {
                const auto arc = edges[j];
                const int score = previous[i] + static_cast<int>(arc & 15u);
                int& best = next[arc >> 4];
                best = std::max(best, score);
            }
        }
        return next;
    }
    int best(const Weights& weights) const {
        int maximum = absent;
        for (std::size_t i = 0; i < weights.size(); ++i)
            if (accept[i]) maximum = std::max(maximum, weights[i]);
        return maximum;
    }
    static bool upper_bound(const Weights& early, const Weights& late) {
        for (std::size_t i = 0; i < early.size(); ++i)
            if (late[i] != absent && (early[i] == absent || late[i] > early[i] + 48))
                return false;
        return true;
    }

public:
    Columns() {
        masks.reserve(full + 1);
        for (int bits = 0; bits <= full; ++bits) masks.emplace_back(bits);
        intern(0);
        for (std::size_t i = 0; i < keys.size(); ++i) {
            offsets.push_back(edges.size());
            if (keys[i] == finished) {
                accept.push_back(true);
                edge(finished, 0);
                continue;
            }
            const Boundary old(keys[i]);
            accept.push_back(old.components == 1);
            // Unavailable occupied rows cannot have a right neighbor. A component
            // with a single available row must use it when the next column is nonempty.
            const int optional = full & ~(old.occupied & ~old.ports) & ~old.mandatory;
            for (int sub = optional;; sub = (sub - 1) & optional) {
                extend(old, sub | old.mandatory);
                if (sub == 0) break;
            }
            if (old.mandatory) extend(old, 0);
        }
        offsets.push_back(edges.size());
        std::cout << "states " << keys.size() << " edges " << edges.size() << std::endl;
        std::unordered_map<Key, unsigned>().swap(index);
    }

    void verify() const {
        constexpr int limit = 96;
        std::vector<Weights> v(1, Weights(keys.size(), absent));
        v[0][0] = 0;
        const int initial[] = {0, 13, 20, 28, 36, 43, 51};
        for (int n = 1; n <= limit; ++n) {
            v.push_back(advance(v.back()));
            const int predicted = n < 7 ? initial[n] : 8 * n + 3 + ((n + 2) % 6 < 3);
            if (best(v.back()) != predicted) throw std::runtime_error("formula mismatch at " + std::to_string(n));
        }
        int anchor = 1;
        while (anchor <= limit - 6 && !upper_bound(v[anchor], v[anchor + 6])) ++anchor;
        if (anchor > limit - 6) throw std::runtime_error("upper bound absent");
        std::cout << "forward upper anchor " << anchor << std::endl;
        Weights lower = v[anchor];
        for (int pass = 1;; ++pass) {
            Weights pushed = lower;
            for (int j = 0; j < 6; ++j) pushed = advance(pushed);
            int removed = 0, support = 0;
            for (std::size_t i = 0; i < lower.size(); ++i) {
                if (lower[i] == absent) continue;
                if (pushed[i] == absent || pushed[i] < lower[i] + 48) {
                    lower[i] = absent;
                    ++removed;
                } else ++support;
            }
            std::cout << "lower pass " << pass << " removed " << removed
                      << " support " << support << std::endl;
            if (!support) throw std::runtime_error("empty lower bound");
            if (!removed) break;
        }
        int run = 0;
        for (int n = anchor; n <= limit; ++n) {
            run = best(lower) == best(v[n]) ? run + 1 : 0;
            if (run == 6) {
                std::cout << "certified from " << n - 5 << " with period 6 and gain 48" << std::endl;
                return;
            }
            lower = advance(lower);
        }
        throw std::runtime_error("lower bound failed");
    }
};

int main() {
    try {
        Columns().verify();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
