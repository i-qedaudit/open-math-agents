// A transfer computation for the maximum number of vertices in an induced grid path.
// Compile with c++ -O3 -std=c++20. Usage: snake HEIGHT COLUMNS [PERIOD GAIN ANCHOR].
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key = std::uint64_t;
using Values = std::vector<int>;
constexpr Key done = std::numeric_limits<Key>::max();
constexpr int unreachable = -1000000000;
constexpr int max_height = 15;
// The boundary consists of two vertical segments. At height at most 15
// their total number of occupied runs is at most 8. Each component meets
// at least one run, so a canonical symbol is at most 17; 18^15 fits in 64 bits.
constexpr Key radix = 18;
using Cells = std::array<int, max_height>;

struct State {
    Cells cells{};
    int components = 0;
};

struct Layer {
    std::vector<Key> keys;
    std::unordered_map<Key, int> indices;
    std::vector<std::array<int, 2>> arcs;

    int intern(Key key) {
        const auto [it, fresh] = indices.try_emplace(key, static_cast<int>(keys.size()));
        if (fresh) keys.push_back(key);
        return it->second;
    }
};

class Machine {
    int height;
    std::vector<Layer> layers;
    Values terminal;

    // Frontier symbols are 0 for vacant, 1 for saturated, and 2*label+degree
    // for a component's live vertex of degree 0 or 1. Labels start at 1.
    State unpack(Key key) const {
        State state;
        for (int j = height - 1; j >= 0; --j) {
            const int symbol = static_cast<int>(key % radix);
            key /= radix;
            state.cells[j] = symbol;
            state.components = std::max(state.components, symbol / 2);
        }
        return state;
    }

    // Return the unique representation, or reject a permanently disconnected prefix.
    bool canonical(const Cells& cells, int expected, int row, Key& result) const {
        std::array<int, max_height + 2> labels{};
        int count = 0;
        int live = 0;
        Key key = 0;
        for (int j = 0; j < height; ++j) {
            int symbol = cells[j];
            if (symbol >= 2) {
                int& label = labels[symbol / 2];
                if (label == 0) label = ++count;
                ++live;
                // Only the cell just processed can still have two unprocessed neighbors.
                if ((symbol % 2 == 0) && j == row && row + 1 < height) ++live;
                symbol = 2 * label + symbol % 2;
            }
            if (static_cast<Key>(symbol) >= radix)
                throw std::runtime_error("noncanonical frontier digit");
            key = radix * key + static_cast<Key>(symbol);
        }
        if (count < expected) {
            if (expected != 1) return false;
            result = done;
            return true;
        }
        // Each path component has two free degree slots, including a singleton.
        // An extension ending in one path has at most two slots left permanently unused.
        if (2 * count - live > 2) return false;
        result = key;
        return true;
    }

    bool transfer(const State& old, int row, bool occupy, Key& result) const {
        Cells cells = old.cells;
        const int left = cells[row];
        if (!occupy) {
            cells[row] = 0;
            return canonical(cells, old.components, row, result);
        }
        const int previous = row == 0 ? 0 : cells[row - 1];
        if (left == 1 || previous == 1) return false;
        const int horizontal = left / 2;
        const int vertical = previous / 2;
        if (horizontal != 0 && horizontal == vertical) return false;
        const int degree = (horizontal != 0) + (vertical != 0);
        const int label = horizontal ? horizontal : (vertical ? vertical : old.components + 1);
        if (degree == 2)
            for (int& symbol : cells)
                if (symbol / 2 == vertical) symbol = 2 * horizontal + symbol % 2;
        if (vertical != 0)
            cells[row - 1] = (previous % 2 == 1) ? 1 : 2 * label + 1;
        cells[row] = degree == 2 ? 1 : (2 * label + degree);
        return canonical(cells, old.components + 1 - degree, row, result);
    }

    Values column(const Values& after) const {
        Values current, previous;
        const Values* input = &after;
        for (int row = height - 1; row >= 0; --row) {
            const auto& arcs = layers[row].arcs;
            current.resize(arcs.size());
            for (std::size_t i = 0; i < arcs.size(); ++i) {
                const auto [skip, take] = arcs[i];
                int best = skip < 0 ? unreachable : (*input)[skip];
                if (take >= 0 && (*input)[take] != unreachable)
                    best = std::max(best, (*input)[take] + 1);
                current[i] = best;
            }
            previous.swap(current);
            input = &previous;
        }
        return previous;
    }

public:
    explicit Machine(int h) : height(h), layers(h) {
        layers[0].intern(0);
        bool changed;
        do {
            changed = false;
            for (int row = 0; row < height; ++row) {
                Layer& layer = layers[row];
                Layer& next = layers[(row + 1) % height];
                while (layer.arcs.size() < layer.keys.size()) {
                    changed = true;
                    const Key key = layer.keys[layer.arcs.size()];
                    std::array<int, 2> targets{-1, -1};
                    if (key == done) {
                        targets[0] = next.intern(done);
                    } else {
                        const State old = unpack(key);
                        for (int decision : {0, 1}) {
                            Key next_key;
                            if (transfer(old, row, decision != 0, next_key))
                                targets[decision] = next.intern(next_key);
                        }
                    }
                    layer.arcs.push_back(targets);
                }
            }
        } while (changed);
        for (const Key key : layers[0].keys) {
            const bool accept = key == done || unpack(key).components == 1;
            terminal.push_back(accept ? 0 : unreachable);
        }
        std::cout << "states";
        for (Layer& layer : layers) {
            std::cout << ' ' << layer.keys.size();
            std::vector<Key>().swap(layer.keys);
            std::unordered_map<Key, int>().swap(layer.indices);
        }
        std::cout << std::endl;
    }

    void run(int limit, int period, int gain, int anchor) const {
        if (period < 0 || period > limit || (period && (gain < 1 || gain > max_height * limit ||
                anchor < -1 || anchor > limit - period)))
            throw std::runtime_error("invalid certificate parameters");
        if (!period) {
            Values current = terminal;
            for (int n = 1; n <= limit; ++n) {
                current = column(current);
                std::cout << "T " << n << ' ' << current[0] << '\n';
                if (n % 12 == 0) std::cout.flush();
            }
            return;
        }
        std::vector<Values> history{terminal};
        for (int n = 1; n <= limit; ++n) {
            Values next = column(history.back());
            if (height == 13 && period == 6 && gain == 48) {
                const std::array<int, 7> initial{0, 13, 20, 28, 36, 43, 51};
                const int residue = n % 6;
                const int expected = n < 7 ? initial[n] :
                    8 * n + 3 + (residue == 0 || residue == 4 || residue == 5);
                if (next[0] != expected) throw std::runtime_error("height-13 prefix disagrees");
            }
            if (height == 14 && period == 6 && gain == 52) {
                const std::array<int, 18> initial{0,14,21,30,38,46,55,64,72,82,89,98,107,115,123,134,142,150};
                const std::array<int, 6> base{159,168,176,186,194,203};
                const int expected = n < 18 ? initial[n] : base[(n-18)%6] + 52*((n-18)/6);
                if (next[0] != expected) throw std::runtime_error("height-14 prefix disagrees");
            }
            if (height == 15 && period == 6 && gain == 56) {
                const std::array<int, 26> initial{0,15,23,32,41,49,59,68,77,87,96,105,115,123,
                    134,142,152,162,171,179,190,199,208,218,227,235};
                const std::array<int, 3> base{246,255,264};
                const int expected = n < 26 ? initial[n] : base[(n-26)%3] + 28*((n-26)/3);
                if (next[0] != expected) throw std::runtime_error("height-15 prefix disagrees");
            }
            std::cout << "T " << n << ' ' << next[0] << '\n';
            history.push_back(std::move(next));
            if (n % 10 == 0) std::cout.flush();
        }
        if (anchor == -1) {
            for (anchor = 1; anchor + period <= limit; ++anchor) {
                bool bounded = true;
                for (std::size_t i = 0; i < history[anchor].size(); ++i) {
                    const int early = history[anchor][i];
                    const int late = history[anchor + period][i];
                    if (late != unreachable && (early == unreachable || late > early + gain)) {
                        bounded = false;
                        break;
                    }
                }
                if (bounded) break;
            }
        }
        std::cout << "anchor " << anchor << std::endl;
        if (anchor > limit - period)
            throw std::runtime_error("invalid certificate parameters");
        const Values& upper = history[anchor];
        const Values& later = history[anchor + period];
        int failures = 0;
        for (std::size_t i = 0; i < upper.size(); ++i)
            if (later[i] != unreachable &&
                (upper[i] == unreachable || later[i] > upper[i] + gain)) ++failures;
        std::cout << "upper_failures " << failures << std::endl;
        if (failures) throw std::runtime_error("upper certificate failed");

        Values lower = upper;
        for (int pass = 1;; ++pass) {
            Values propagated = lower;
            for (int j = 0; j < period; ++j) propagated = column(propagated);
            int removed = 0;
            int support = 0;
            for (std::size_t i = 0; i < lower.size(); ++i) {
                if (lower[i] == unreachable) continue;
                if (propagated[i] == unreachable || propagated[i] < lower[i] + gain) {
                    lower[i] = unreachable;
                    ++removed;
                } else {
                    ++support;
                }
            }
            std::cout << "lower_pass " << pass << " removed " << removed
                      << " support " << support << std::endl;
            if (!removed) break;
            if (!support) throw std::runtime_error("empty lower certificate");
        }
        // A finite delay may be needed before the retained support attains the upper bound.
        int run_length = 0;
        for (int r = 0; r <= limit - anchor; ++r) {
            std::cout << "bound " << (anchor + r) << ' ' << lower[0] << ' '
                      << history[anchor + r][0] << '\n';
            if (lower[0] == history[anchor + r][0]) ++run_length;
            else run_length = 0;
            if (run_length >= period) {
                std::cout << "certified_from " << (anchor + r + 1 - period)
                          << " period " << period << " gain " << gain << std::endl;
                return;
            }
            lower = column(lower);
        }
        throw std::runtime_error("lower certificate did not attain all residues");
    }
};

int main(int argc, char** argv) {
    if (argc != 3 && argc != 6) {
        std::cerr << "usage: snake HEIGHT COLUMNS [PERIOD GAIN ANCHOR]\n";
        return 2;
    }
    try {
        const int height = std::stoi(argv[1]);
        const int limit = std::stoi(argv[2]);
        if (height < 1 || height > max_height || limit < 1 || limit > 10000)
            throw std::runtime_error("height or limit out of range");
        const int period = argc == 6 ? std::stoi(argv[3]) : 0;
        const int gain = argc == 6 ? std::stoi(argv[4]) : 0;
        const int anchor = argc == 6 ? std::stoi(argv[5]) : 0;
        Machine(height).run(limit, period, gain, anchor);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
