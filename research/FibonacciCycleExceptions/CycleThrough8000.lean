import CycleRangeProof
import CycleRangeCertificate

namespace CycleExceptions

open OMA.S_oeis_a401899

theorem large_family_values {n : ℕ} (hn : n∈highFamily) : a n = 3*(n/4) := by
  have atFib (k : ℕ) (hk : 4 ≤ k) (t : ℕ) (ht : t = 4*Nat.fib k) : a t = 3*(t/4) := by
    rw [ht, OMA.solution.2 k hk]
    simp
  simp only [highFamily, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact atFib 12 (by decide) _ (by decide)
  · exact atFib 13 (by decide) _ (by decide)
  · exact atFib 14 (by decide) _ (by decide)
  · exact atFib 15 (by decide) _ (by decide)
  · exact atFib 16 (by decide) _ (by decide)
  · exact atFib 17 (by decide) _ (by decide)

theorem through_8000 {n : ℕ} (hn : 400 < n) (hN : n ≤ 8000) :
    a n = if n∈highFamily then 3*(n/4) else n := by
  split
  · exact large_family_values ‹_›
  rename_i hx
  have sb := range_score hn hN hx
  have empty : {r : ℝ | FibcycleSpectrum.raw n r = 1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨q, rfl⟩ := small_score_rational (by omega) hr sb.1 (lt_of_le_of_lt sb.2 (by decide))
    have key := (rational_repeats n (by omega) q).mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at key
    rcases key with ⟨_, h|h|h|h⟩|⟨_, h⟩ <;> omega
  simpa [empty] using FibcycleSpectrum.periodic_count n (by omega)

end CycleExceptions
