import CycleClassification

namespace CycleExceptions

open Polynomial FibcycleRawBridge

/-- The large-evaluation estimate of the earlier certificate, with the exponent retained. -/
theorem degree_bound {A H : ℤ[X]} (hm : H.Monic) (d : H ∣ A)
    (hroots : ∀ z : ℂ, aeval z A = 0 → ‖z‖ ≤ 16) :
    993^H.natDegree ≤ (H.eval 1009).natAbs := by
  classical
  let f := Int.castRingHom ℂ
  let P := H.map f
  have mon : P.Monic := hm.map f
  have pb : ∀ z ∈ P.roots, ‖z‖ ≤ 16 := by
    intro z hz
    apply hroots z
    have hzero : P.eval z = 0 := (Polynomial.mem_roots mon.ne_zero).mp hz
    have hA := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd f d) hzero
    simpa [Polynomial.eval_map, Polynomial.aeval_def, f] using hA
  have bound := FibcycleRootBounds.eval_far P mon pb
  have val : P.eval (1009:ℂ) = f (H.eval 1009) := by
    simpa [P, f] using Polynomial.eval_map_apply (f:=f) (p:=H) (1009:ℤ)
  rw [val, show P.natDegree = H.natDegree from hm.natDegree_map f] at bound
  have q : (993:ℝ)^H.natDegree ≤ ((H.eval 1009).natAbs:ℝ) := by
    simpa [f, Complex.norm_intCast, Nat.cast_natAbs] using bound
  exact_mod_cast q

theorem small_score_rational {n : ℕ} (hn : 0 < n) {r : ℝ} (h : FibcycleSpectrum.raw n r = 1)
    (pos : 0 < FibcycleResidual.score (fibPrefix n).reverse)
    (bound : FibcycleResidual.score (fibPrefix n).reverse < 993^2) : ∃ q : ℚ, (q:ℝ) = r := by
  let l := (fibPrefix n).reverse
  have hl : l ≠ [] := by
    intro hf
    have := congrArg List.length hf
    simp [l] at this
    omega
  rw [raw_word, realZeros] at h
  obtain ⟨ha, hb, hc, hd⟩ := h
  let y := -2*r
  have hi : IsIntegral ℤ y := ⟨A l, FibcyclePoly.monic_entry hl, ha⟩
  let H := minpoly ℤ y
  have mon : H.Monic := minpoly.monic hi
  have Hdiv : H ∣ A l := minpoly.isIntegrallyClosed_dvd hi ha
  have high := Nat.le_of_dvd pos (FibcycleFactorCheck.factor_dvd_common Hdiv
    (minpoly.isIntegrallyClosed_dvd hi hb) (minpoly.isIntegrallyClosed_dvd hi hc)
    (minpoly.isIntegrallyClosed_dvd hi hd))
  have low := degree_bound mon Hdiv (FibcyclePolynomialRadius.root_bound hl)
  change (H.eval 1009).natAbs ≤ FibcycleResidual.score (fibPrefix n).reverse at high
  have small : H.natDegree ≤ 1 := by
    by_contra! hn'
    have hh : (993:ℕ)^2 ≤ 993^H.natDegree := Nat.pow_le_pow_right (by decide) hn'
    exact (not_lt_of_ge (hh.trans (low.trans high))) bound
  have deg : 0 < H.natDegree := minpoly.natDegree_pos hi
  have eqH := mon.eq_X_add_C (show H.natDegree = 1 by omega)
  have atRoot := congrArg (fun p : ℤ[X] => aeval y p) eqH
  have zero : aeval y H = 0 := minpoly.aeval _ _
  rw [zero, map_add, aeval_X, aeval_C] at atRoot
  change 0 = -2*r+(H.coeff 0:ℝ) at atRoot
  refine ⟨(H.coeff 0:ℚ)/2,?_⟩
  push_cast
  linarith

end CycleExceptions
