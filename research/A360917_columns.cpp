// Independent whole-column verifier for fixed-height induced-path formulas.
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
constexpr int absent = -1000000000;

template<int h>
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

template<int h>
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

template<int h>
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

template<int h>
class Columns {
    static constexpr int full = (1 << h) - 1;
    std::vector<Mask<h>> masks;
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
    void extend(const Boundary<h>& old, int bits) {
        if (bits == 0) {
            if (old.components == 0) edge(0, 0);
            if (old.components == 1) edge(finished, 0);
            return;
        }
        const Mask<h>& shape = masks[bits];
        const int contacts = old.occupied & bits;
        if (contacts & shape.internal) return;
        const int expected = old.components + shape.runs - masks[contacts].size;
        if (expected < 1) return;
        const int ports = bits & ~(shape.internal | (contacts & shape.near));
        if (2 * expected > masks[ports].size + 2) return;
        for (int j = 0; j < old.components; ++j)
            if ((contacts & old.port_set[j]) == 0) return;

        Partition<h> partition(old.components + shape.runs);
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
    static bool upper_bound(const Weights& early, const Weights& late, int gain) {
        for (std::size_t i = 0; i < early.size(); ++i)
            if (late[i] != absent && (early[i] == absent || late[i] > early[i] + gain))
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
            const Boundary<h> old(keys[i]);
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

    void verify(const std::vector<int>& initial, const std::vector<int>& residue, int shift) const {
        const int period = static_cast<int>(residue.size());
        constexpr int limit = 116;
        std::vector<Weights> v(1, Weights(keys.size(), absent));
        v[0][0] = 0;
        for (int n = 1; n <= limit; ++n) {
            v.push_back(advance(v.back()));
            const int predicted = static_cast<std::size_t>(n) <= initial.size() ? initial[n - 1] :
                n / period * shift + residue[n % period];
            if (best(v.back()) != predicted)
                throw std::runtime_error("formula mismatch at " + std::to_string(n));
        }
        int anchor = 0, stride = 0, gain = 0;
        for (int multiple = 1; multiple <= 8 && !anchor; ++multiple) {
            stride = period * multiple;
            gain = shift * multiple;
            for (int a = 1; a + stride <= limit; ++a) {
                if (upper_bound(v[a], v[a + stride], gain)) {
                    anchor = a;
                    break;
                }
            }
        }
        if (!anchor) throw std::runtime_error("upper bound absent");
        std::cout << "forward upper anchor " << anchor << " period " << stride
                  << " gain " << gain << std::endl;
        Weights lower = v[anchor];
        for (int pass = 1;; ++pass) {
            Weights pushed = lower;
            for (int j = 0; j < stride; ++j) pushed = advance(pushed);
            int removed = 0, support = 0;
            for (std::size_t i = 0; i < lower.size(); ++i) {
                if (lower[i] == absent) continue;
                if (pushed[i] == absent || pushed[i] < lower[i] + gain) {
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
            if (run == stride) {
                std::cout << "certified from " << n - stride + 1 << " with period " << stride << " and gain " << gain << std::endl;
                return;
            }
            lower = advance(lower);
        }
        throw std::runtime_error("lower bound failed");
    }
};

int main(int argc, char** argv) {
    try {
        if (argc > 2) throw std::runtime_error("usage: columns [13|14|15]");
        const int height = argc == 2 ? std::stoi(argv[1]) : 13;
        switch (height) {
        case 13:
            Columns<13>().verify({13, 20, 28, 36, 43, 51}, {4, 11, 19, 27, 36, 44}, 48);
            break;
        case 14:
            Columns<14>().verify({14, 21, 30, 38, 46, 55, 64, 72, 82, 89, 98, 107, 115, 123, 134, 142, 150},
                    {3, 12, 20, 30, 38, 47}, 52);
            break;
        case 15:
            Columns<15>().verify({15, 23, 32, 41, 49, 59, 68, 77, 87, 96, 105, 115, 123,
                    134, 142, 152, 162, 171, 179, 190, 199, 208, 218, 227, 235}, {3, 12, 22}, 28);
            break;
        default:
            throw std::runtime_error("usage: columns [13|14|15]");
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
