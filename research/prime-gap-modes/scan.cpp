#include <primesieve.hpp>
#include <algorithm>
#include <cstdint>
#include <string>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using U64 = std::uint64_t;
using I64 = std::int64_t;

struct Leaders {
  std::vector<U64> counts = std::vector<U64>(4096);
  U64 good = 0, bad = 1, otherMultiple = 0;
  void add(U64 value) {
    if (value >= counts.size()) counts.resize(value + 1);
    U64 count = ++counts[value];
    if (value % 120 == 0 && value != 120 && value != 240 &&
        (count > counts[otherMultiple] || (count == counts[otherMultiple] && value < otherMultiple)))
      otherMultiple = value;
    U64& leader = value % 120 == 0 ? good : bad;
    if (count > counts[leader] || (count == counts[leader] && value < leader))
      leader = value;
  }
  I64 margin() const {
    return I64(counts[good]) - I64(counts[bad]);
  }
};

struct Minimum {
  I64 margin = std::numeric_limits<I64>::max();
  U64 index = 0;
  void observe(I64 value, U64 n) {
    if (value < margin) { margin = value; index = n; }
  }
};

int main(int argc, char** argv) {
  U64 end = argc > 1 ? std::stoull(argv[1]) : 2000000000ULL;
  U64 begin = argc > 2 ? std::stoull(argv[2]) : 1000000001ULL;
  if (begin < 1 || begin > end || end > 100000000000ULL)
    throw std::invalid_argument("expected 1 <= begin <= end <= 10^11");
  primesieve::iterator it;
  U64 p = it.next_prime(), r = it.next_prime(), q = 0;
  Leaders raw, actual;
  Minimum min_actual, min_raw120, block_raw120;
  U64 wraps = 0, last_wrap = 0;
  U64 first_tie = 0, first_240_ahead = 0, last_120_ahead = 0, last_tie = 0;
  Minimum min_other_multiple;
  for (U64 n = 1; n <= end; ++n) {
    q = it.next_prime();
    U64 product;
    if (__builtin_mul_overflow(q - p, q - r, &product))
      throw std::overflow_error("gap product");
    U64 value = product;
    if (product >= q) {
      ++wraps;
      last_wrap = n;
      value = product % q;
    }
    if (n <= 10000 && value != static_cast<U64>((static_cast<unsigned __int128>(p) * r) % q))
      throw std::logic_error("residue mismatch");
    raw.add(product);
    actual.add(value);
    if (n >= begin) {
      if (n == 2000000001ULL) block_raw120 = Minimum{};
      U64 c120 = actual.counts[120], c240 = actual.counts[240];
      if (c120 == c240) {
        if (!first_tie) first_tie = n;
        last_tie = n;
      } else if (c240 > c120) {
        if (!first_240_ahead) first_240_ahead = n;
      } else {
        last_120_ahead = n;
      }
      min_other_multiple.observe(I64(std::max(c120, c240)) - I64(actual.counts[actual.otherMultiple]), n);
      min_actual.observe(actual.margin(), n);
      I64 raw_lead = I64(raw.counts[120]) - I64(raw.counts[raw.bad]);
      min_raw120.observe(raw_lead, n);
      block_raw120.observe(raw_lead, n);
    }
    if (n >= begin && (n == begin || n == end || n == 1050000000ULL || n == 2000000000ULL)) {
      std::cout << "{\"n\":" << n << ",\"third_prime\":" << q
        << ",\"good_leader\":" << actual.good << ",\"good_frequency\":" << actual.counts[actual.good]
        << ",\"bad_leader\":" << actual.bad << ",\"bad_frequency\":" << actual.counts[actual.bad]
        << ",\"count120\":" << actual.counts[120] << ",\"count240\":" << actual.counts[240]
        << ",\"raw120\":" << raw.counts[120] << ",\"raw_bad_leader\":" << raw.bad
        << ",\"raw_bad_frequency\":" << raw.counts[raw.bad]
        << ",\"min_actual_margin\":" << min_actual.margin << ",\"min_actual_at\":" << min_actual.index
        << ",\"min_raw120_margin\":" << min_raw120.margin << ",\"min_raw120_at\":" << min_raw120.index
        << ",\"block_raw120_margin\":" << block_raw120.margin << ",\"block_raw120_at\":" << block_raw120.index
        << ",\"first_tie_120_240\":" << first_tie << ",\"first_240_ahead\":" << first_240_ahead
        << ",\"last_120_ahead\":" << last_120_ahead << ",\"last_tie_120_240\":" << last_tie
        << ",\"min_other_multiple_margin\":" << min_other_multiple.margin
        << ",\"min_other_multiple_at\":" << min_other_multiple.index
        << ",\"wraps\":" << wraps << ",\"last_wrap\":" << last_wrap << "}\n" << std::flush;
    }
    p = r;
    r = q;
  }
}
