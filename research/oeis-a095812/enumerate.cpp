#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int limit = 1809322;
    std::vector<std::uint32_t> count(limit + 1);
    std::uint64_t triples = 0;
    for (int x = 1; 3*x*x <= limit; ++x) {
        for (int y = x; x*x + 2*y*y <= limit; ++y) {
            const int pair = x*x + y*y;
            for (int z = y; pair + z*z <= limit; ++z) {
                ++count[pair + z*z];
                ++triples;
            }
        }
    }
    std::array<int, 35> largest{};
    for (int n = 1; n <= limit; ++n) {
        if (n%4 && count[n] >= 1 && count[n] <= 34) largest[count[n]] = n;
    }
    std::cout << "triples " << triples << "\n";
    for (int i = 1; i <= 34; ++i) std::cout << i << ' ' << largest[i] << '\n';
    std::cout << "at_cutoff " << count[limit] << '\n';
}
