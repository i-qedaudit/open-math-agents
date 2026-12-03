#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using N = std::uint64_t;
using Wide = __uint128_t;

struct DivisorFunctions {
    N tau = 1;
    N sigma = 1;
};

static void require(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

static std::vector<unsigned> sieve(unsigned limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (p <= limit / p)
            for (unsigned k = p*p; k <= limit; k += p) composite[k] = true;
    }
    return primes;
}

static DivisorFunctions divisor_functions(N n, const std::vector<unsigned>& primes) {
    DivisorFunctions result;
    for (N p : primes) {
        if (p > n / p) break;
        if (n % p) continue;
        unsigned e = 0;
        N geometric = 1;
        do {
            ++e;
            geometric = 1 + p*geometric;
            n /= p;
        } while (n % p == 0);
        result.tau *= e+1;
        result.sigma *= geometric;
    }
    if (n > 1) {
        result.tau *= 2;
        result.sigma *= n+1;
    }
    return result;
}

// For p >= 16 we have (e+1)^4 <= 16^e <= p^e. For the six
// smaller primes verify (e+1)^4 <= c[p]*p^e at every exponent
// possible below the requested bound. Their constants multiply to 19680.
static unsigned divisor_count_bound(N bound) {
    const std::array<unsigned,6> primes{2,3,5,7,11,13};
    const std::array<unsigned,6> constants{41,10,4,3,2,2};
    N product = 1;
    for (unsigned i = 0; i < primes.size(); ++i) {
        const unsigned p = primes[i];
        const unsigned c = constants[i];
        product *= c;
        N power = 1;
        for (N e = 0; ; ++e) {
            Wide f = e+1;
            require(f*f*f*f <= Wide(c)*power,"prime-power bound failed");
            if (power > bound/p) break;
            power *= p;
        }
    }
    require(product == 19680,"wrong product of constants");
    unsigned t = 1;
    while (true) {
        Wide f = t+1;
        if (f*f*f*f > Wide(product)*bound) return t;
        ++t;
    }
}

class Check {
    N bound, overflow;
    unsigned threshold, top;
    std::vector<unsigned> primes;
    std::vector<DivisorFunctions> values;
    std::vector<std::vector<unsigned>> fibers, factors;
    std::map<std::pair<unsigned,unsigned>,N> smallest;
    N nodes = 0;
    unsigned fibers_checked = 0;
    N answer = 0;
    unsigned answer_target = 0;

    N multiply(N a, N b) const {
        if (a > bound/b) return overflow;
        return a*b;
    }

    N power(unsigned p, unsigned e) const {
        N result = 1;
        for (unsigned k = 0; k < e; ++k) {
            result = multiply(result,p);
            if (result == overflow) return result;
        }
        return result;
    }

    // The smallest m with tau(m)=r whose primes are all >= primes[i].
    // If m uses q_1 < ... < q_j, replacing q_h by primes[i+h-1]
    // preserves all exponents and tau, and only decreases m.
    N least_remaining(unsigned i, unsigned r) {
        if (r == 1) return 1;
        const auto key = std::make_pair(i,r);
        auto hit = smallest.find(key);
        if (hit != smallest.end()) return hit->second;
        N best = overflow;
        for (unsigned f : factors[r]) {
            N part = power(primes.at(i),f-1);
            if (part >= best) break;
            N tail = least_remaining(i+1,r/f);
            best = std::min(best,multiply(part,tail));
        }
        smallest.emplace(key,best);
        return best;
    }

    bool explore(unsigned i, unsigned r, N current, const std::vector<unsigned>& pending) {
        ++nodes;
        if (pending.size() < threshold) return false;
        N budget = bound/current;
        N least = least_remaining(i,r);
        if (least > budget) return false;
        if (std::count(pending.begin(),pending.end(),1U) >= threshold) {
            answer = current*least;
            return true;
        }
        if (r == 1) return false;

        const unsigned p = primes.at(i);
        // Every compatible k has exactly one of these p-adic exponents.
        // For e=0 the divisor-count factor is 1. For each other e it is
        // e+1 and must divide r.
        const auto descend = [&](unsigned e, unsigned next_r, N part) {
            std::vector<unsigned> next;
            for (unsigned d : pending) {
                unsigned u = d;
                unsigned stripped = 0;
                while (stripped < e && u % p == 0) {
                    ++stripped;
                    u /= p;
                }
                if (u % p == 0 || u > budget/part || values[u].tau > next_r) continue;
                next.push_back(u);
            }
            return explore(i+1,next_r,current*part,next);
        };
        if (descend(0,r,1)) return true;
        for (unsigned f : factors[r]) {
            N part = power(p,f-1);
            if (part > budget) break;
            if (descend(f-1,r/f,part)) return true;
        }
        return false;
    }

public:
    Check(N b, unsigned h) : bound(b), overflow(b+1), threshold(h),
        top(divisor_count_bound(b)), primes(sieve(std::max(2048U,2*top+100))),
        values(top+1), fibers(top+1), factors(top+1) {
        for (unsigned d = 1; d <= top; ++d) {
            values[d] = divisor_functions(d,primes);
            if (values[d].sigma <= top) fibers[values[d].sigma].push_back(d);
        }
        for (unsigned f = 2; f <= top; ++f)
            for (unsigned r = f; r <= top; r += f) factors[r].push_back(f);
    }

    void run() {
        for (unsigned t = 1; t <= top; ++t) {
            if (fibers[t].size() < threshold) continue;
            ++fibers_checked;
            if (explore(0,t,1,fibers[t])) {
                answer_target = t;
                break;
            }
        }
        std::cout << "range 1.." << bound << ", threshold " << threshold
                  << ", divisor-count bound " << top << ", fibers tested "
                  << fibers_checked << ", search nodes " << nodes << "\n";
        if (!answer) {
            std::cout << "No integer in the range reaches the threshold.\n";
            return;
        }
        require(divisor_functions(answer,primes).tau == answer_target,"reported divisor count is wrong");
        std::vector<unsigned> witnesses;
        for (unsigned d : fibers[answer_target]) if (answer % d == 0) witnesses.push_back(d);
        require(witnesses.size() >= threshold,"reported witnesses do not divide the answer");
        std::cout << "Witness " << answer << ", tau " << answer_target
                  << ", qualifying divisors " << witnesses.size() << "\n";
        for (unsigned d : witnesses) std::cout << d << ' ';
        std::cout << "\n";
    }
};

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "Usage: verify UPPER_BOUND THRESHOLD\n";
        return 2;
    }
    N bound = std::stoull(argv[1]);
    unsigned threshold = std::stoul(argv[2]);
    require(bound > 0 && bound <= 1000000000000000ULL && threshold > 0,"unsupported input");
    Check(bound,threshold).run();
}
