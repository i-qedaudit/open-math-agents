import BandExtrema

namespace TotientGap

/-- The source's absolute gap is the natural absolute value of an integer difference. -/
theorem absolute_distance (n d : ℕ) :
    Nat.dist n (weight d) = ((n : ℤ) - (d : ℤ) * d.totient).natAbs := by
  unfold Nat.dist weight
  rw [← Nat.cast_mul]
  omega

theorem source_minimum {n : ℕ} (hn : 2 ≤ n) :
    (∃ d : ℕ, 1 < d ∧ d ∣ n ∧ gap n = ((n : ℤ) - (d : ℤ) * d.totient).natAbs) ∧
      ∀ d : ℕ, 1 < d → d ∣ n → gap n ≤ ((n : ℤ) - (d : ℤ) * d.totient).natAbs := by
  simp_rw [← absolute_distance]
  exact ⟨attained hn, fun _ hd hdiv => gap_le hd hdiv (by omega)⟩

theorem source_band {q n : ℕ} (hq : q.Prime) :
    Band q n ↔ 2 ≤ n ∧ (gap n : ℤ) = (n : ℤ) - (q : ℤ)*(q-1) := by
  have hcast : ((q*(q-1) : ℕ) : ℤ) = (q : ℤ) * (q-1) := by
    rw [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one]
  rw [← hcast, Band]
  omega

/-- Conjecture 1.18 in the signed formulation. -/
theorem source_cubic_bound {q : ℕ} (hq : q.Prime) :
    let E : Set ℕ := {n | (2 ≤ n ∧ (gap n : ℤ) = (n : ℤ) - (q : ℤ)*(q-1)) ∧
      ¬∃ r, r.Prime ∧ n=q*r}
    E.Finite ∧ E ⊆ Set.Icc 1 (q^3) := by
  simp only [← source_band hq]
  exact ⟨exceptions_finite hq, fun n hn => ⟨by have := (exceptions_contained hq hn).1; omega,
    (exceptions_contained hq hn).2⟩⟩

/-- Corrected equality characterization on all positive values of v. -/
theorem source_fiber_equality {v : ℕ} (hv : 0 < v) :
    {n : ℕ | 2 ≤ n ∧ gap n = v}.ncard = 2*(v.divisors.card-1) ↔
      v = 1 ∨ (v.Prime ∧ Odd v) := by
  rw [full_fiber hv, Set.ncard_coe_finset]
  exact positive_equality_iff hv

theorem source_fiber_bound {v : ℕ} (hv : 0 < v) :
    {n : ℕ | 2 ≤ n ∧ gap n = v}.ncard ≤ v.divisors.card-1+v.divisors.card/2 := by
  rw [full_fiber hv, Set.ncard_coe_finset]
  exact fiber_bound hv

end TotientGap
