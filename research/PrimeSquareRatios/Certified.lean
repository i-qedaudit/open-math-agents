import GapCheckSound

namespace PrimeRatios.Certificate

open OMA.S_oeis_a263399

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

private theorem firstFour : firstTwo 4 = true := by decide

private theorem rowFour {v : ℕ} (hv : v ≤ 4) : row v = true := by
  interval_cases v <;> decide

/-- A closed kernel proof for unbounded prime indices when the later gap is at most eight. -/
theorem small_gaps {m n : ℕ} {k : ℤ} (e : Hit k m n) (h : pr (n+1)-pr n ≤ 8) :
    k = -9 ∧ m = 5 ∧ n = 11 := checked_gaps 4 firstFour (fun _ hv => rowFour hv) e h

/-- The conjectured exception attains the common ratio 10/7. -/
theorem witness : Hit (-9) 5 11 := by
  have h5 : pr 5 = 11 := by
    change (Nat.nth Nat.Prime 4 : ℤ) = 11
    exact_mod_cast Nat.nth_prime_four_eq_eleven
  have h6 : pr (5+1) = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rw [pr_succ]; change (Nat.nth Nat.Prime 5 : ℤ) = 13
    rw [← hc, Nat.nth_count (by decide : Nat.Prime 13)]; decide
  have h11 : pr 11 = 31 := by
    change (Nat.nth Nat.Prime 10 : ℤ) = 31
    have hc : Nat.count Nat.Prime 31 = 10 := by decide
    rw [← hc, Nat.nth_count (by decide : Nat.Prime 31)]; decide
  have h12 : pr (11+1) = 37 := by
    have hc : Nat.count Nat.Prime 37 = 11 := by decide
    rw [pr_succ]; change (Nat.nth Nat.Prime 11 : ℤ) = 37
    rw [← hc, Nat.nth_count (by decide : Nat.Prime 37)]; decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [h5]; decide
  · rw [h5]; decide
  · rw [h5,h6,h11,h12]; norm_num

end PrimeRatios.Certificate
