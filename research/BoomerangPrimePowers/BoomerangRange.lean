import BoomerangCensus

/-! All prime bases below 16,384 have a short Euclidean certificate. -/
namespace BoomerangRange
open BoomerangWalk BoomerangEuclid BoomerangMinimum BoomerangPrimePowers BoomerangCensus

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem verified : sweep 14 0 = true := by decide +kernel

theorem restricted {p : ℕ} (prime : p.Prime) (bound : p < 16384) (k : ℕ) :
    ∃ w : List Bool, Restricted (p ^ (k + 1)) w ∧ w.head? = some true ∧
      run (p ^ (k + 1)) w = 1 ∧ w.length = a (p ^ (k + 1)) :=
  restricted_of_pass prime (sweep_hit verified (Nat.zero_le p) bound) k

theorem exact_minimum {p : ℕ} (prime : p.Prime) (bound : p < 16384) (k : ℕ) :
    IsLeast (prices p (p ^ k)) (a (p ^ (k + 1))) := by
  obtain ⟨q, pq, qp, price⟩ := passes_sound prime (sweep_hit verified (Nat.zero_le p) bound)
  exact across_exponents prime (Nat.log2_self_le (pow_ne_zero _ prime.ne_zero)) pq qp price k

end BoomerangRange
