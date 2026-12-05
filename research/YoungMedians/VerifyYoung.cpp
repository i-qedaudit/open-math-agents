// Independent exact finite-field census for Thomas Young's polygon medians.
// Build: c++ -O3 -std=c++17 -Wall -Wextra VerifyYoung.cpp -o verify-young
#include <algorithm>
#include <array>
#include <cstdint>
#include <exception>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::uint64_t;
struct Chord { int i, j; };
struct Form { Integer a, b, c; };
struct Field {
    Integer p;
    std::vector<std::array<Integer,2>> midpoint;
    std::vector<Form> lines;
};

bool prime(Integer p) {
    if (p < 2) return false;
    for (Integer k = 2; k <= p/k; ++k) if (p % k == 0) return false;
    return true;
}
Integer power(Integer x, Integer k, Integer p) {
    Integer v = 1;
    for (; k; k >>= 1) {
        if (k & 1) v = v*x % p;
        x = x*x % p;
    }
    return v;
}
Field make_field(int n, Integer start, const std::vector<Chord>& chords) {
    std::vector<int> primes;
    for (int k = 2; k <= n; ++k) if (n % k == 0 && prime(k)) primes.push_back(k);
    auto p = start - (start-1)%n;
    for (;;) {
        do { p += n; } while (!prime(p));
        if (p >= 2000000000ULL) throw std::runtime_error("field exceeds arithmetic bounds");
        Integer z = 0;
        for (Integer b = 2; b < p && !z; ++b) {
            Integer candidate = power(b, (p-1)/n, p);
            bool ok = power(candidate, n, p) == 1;
            for (int d : primes) if (power(candidate, n/d, p) == 1) ok = false;
            if (ok) z = candidate;
        }
        if (!z) throw std::runtime_error("root missing");
        std::vector<Integer> roots(n+1, 1);
        for (int i=1; i<=n; ++i) roots[i] = roots[i-1]*z % p;
        Field f{p, {}, {}};
        for (int j=0; j<n; ++j)
            f.midpoint.push_back({(roots[j]+roots[j+1])%p, (roots[n-j]+roots[n-j-1])%p});
        f.lines.reserve(chords.size());
        for (auto [i,j] : chords) {
            auto [u,v] = f.midpoint[j];
            Integer x=roots[i], y=roots[n-i];
            Integer a=(2*y+p-v)%p, b=(u+2*p-2*x)%p, c=(x*v%p+p-y*u%p)%p;
            Integer denom=(a+b+c)%p;
            if (!denom) break;
            Integer inv=power(denom,p-2,p);
            f.lines.push_back({a*inv%p,b*inv%p,2*c*inv%p});
        }
        if (f.lines.size()==chords.size()) return f;
    }
}
Integer value(const Field& f, int j, int index) {
    auto [u,v] = f.midpoint[j];
    auto [a,b,c] = f.lines[index];
    return (a*u+b*v+c)%f.p;
}
bool expected(int n, const std::array<Chord,3>& triple) {
    const auto [u,v] = triple[0];
    bool reversed_equilateral = true;
    for (auto line : triple) {
        if ((3*(line.i-u))%n || (line.i+line.j-u-v)%n) reversed_equilateral=false;
    }
    if (reversed_equilateral) return true;
    std::vector<Chord> axes, others;
    for (auto l:triple)
        ((2*(l.i-l.j)-1)%n==0 ? axes : others).push_back(l);
    if (axes.size()==3) return true;
    if (axes.size()!=1) return false;
    int a=axes[0].i;
    return (others[0].i+others[1].i-2*a)%n==0 &&
           (others[0].j+others[1].j+1-2*a)%n==0;
}
void check(int n) {
    if (n<3 || n%2==0 || n>4000) throw std::runtime_error("supported odd orders 3..3999");
    std::vector<Chord> chords;
    for (int i=1; i<n; ++i)
        for (int j=0; j<n; ++j)
            if (i!=j && i!=(j+1)%n) chords.push_back({i,j});
    Field first=make_field(n,4ULL*n*n+200,chords);
    Field second=make_field(n,1000000000,chords);
    Field third=make_field(n,1100000000,chords);
    std::vector<int> head(first.p,-1), next(chords.size(),-1);
    std::vector<Integer> second_value(chords.size());
    Integer forced=0;
    for (int j=1; j<=(n-1)/2; ++j) {
        std::fill(head.begin(),head.end(),-1);
        for (int t=0; t<(int)chords.size(); ++t) {
            auto line=chords[t];
            if (line.j==j) continue;
            auto key=value(first,j,t);
            second_value[t]=value(second,j,t);
            for (int s=head[key]; s!=-1; s=next[s]) {
                auto prev=chords[s];
                if (line.i==prev.i || line.j==prev.j || second_value[t]!=second_value[s]) continue;
                if (value(third,j,t)!=value(third,j,s)) continue;
                if (!expected(n,{{{0,j},prev,line}})) {
                    std::cerr<<"candidate order "<<n<<" at (0,"<<j<<"), ("<<prev.i<<","<<prev.j
                             <<"), ("<<line.i<<","<<line.j<<")\n";
                    throw std::runtime_error("unexpected triple");
                }
                ++forced;
            }
            next[t]=head[key];
            head[key]=t;
        }
    }
    std::cout<<n<<" "<<first.p<<" "<<second.p<<" "<<third.p<<" "<<forced<<"\n";
}
int main(int argc, char** argv) {
    try {
        if (argc<2) throw std::runtime_error("provide at least one polygon order");
        for (int a=1; a<argc; ++a) check(std::stoi(argv[a]));
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n"; return 1;
    }
}
