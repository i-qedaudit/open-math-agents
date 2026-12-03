#include <charconv>
#include <cstdint>
#include <fstream>
#include <string_view>
#include <vector>

bool parse_integer(std::string_view text, int& value) {
    const auto end = text.data() + text.size();
    const auto parsed = std::from_chars(text.data(), end, value);
    return parsed.ec == std::errc{} && parsed.ptr == end;
}

int main(int argc, char** argv) {
    int limit, excluded;
    if (argc != 4 || !parse_integer(argv[1], limit) ||
        !parse_integer(argv[3], excluded) || limit < 5 || limit > 100000000 ||
        (excluded != 3 && excluded != 5)) return 1;
    std::ofstream output(argv[2]);
    if (!output) return 1;
    std::vector<int> smallest_factor(limit + 1);
    for (int p = 2; p <= limit; ++p) {
        if (smallest_factor[p]) continue;
        smallest_factor[p] = p;
        if (std::int64_t(p) * p <= limit) {
            for (int multiple = p * p; multiple <= limit; multiple += p) {
                if (!smallest_factor[multiple]) smallest_factor[multiple] = p;
            }
        }
    }
    std::vector<bool> admitted(limit + 1);
    for (int p = 3; p <= limit; p += 2) {
        if (smallest_factor[p] != p || p == excluded || p % 8 == 1) continue;
        int remaining = p - 1;
        while (remaining % 2 == 0) remaining /= 2;
        bool supported = true;
        while (remaining > 1) {
            const int factor = smallest_factor[remaining];
            remaining /= factor;
            if (!admitted[factor] || remaining % factor == 0) {
                supported = false;
                break;
            }
        }
        if (supported) {
            admitted[p] = true;
            output << p << '\n';
        }
    }
    return output ? 0 : 1;
}
