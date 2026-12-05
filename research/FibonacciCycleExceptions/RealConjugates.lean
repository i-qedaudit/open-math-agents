import Mathlib

namespace CycleExceptions

open Polynomial

/-- A real root is rational when its minimal polynomial splits over the reals
and has no other real conjugate. -/
theorem rational_of_unique_conjugate {r : ℝ} {p : ℚ[X]}
    (hp : p.Monic) (hs : (p.map (algebraMap ℚ ℝ)).Splits) (hr : aeval r p = 0)
    (honly : ∀ y : ℝ, aeval y (minpoly ℚ r) = 0 → y = r) :
    ∃ q : ℚ, (q:ℝ) = r := by
  classical
  have hi : IsIntegral ℚ r := ⟨p, hp, hr⟩
  let m := minpoly ℚ r
  let mR := m.map (algebraMap ℚ ℝ)
  have hd : m ∣ p := minpoly.dvd ℚ r hr
  have sm : mR.Splits := hs.of_dvd (by simpa using hp.ne_zero) (Polynomial.map_dvd _ hd)
  have sep : m.Separable := (minpoly.irreducible hi).separable
  have nodup : mR.roots.Nodup := Polynomial.nodup_roots sep.map
  have subset : mR.roots.toFinset ⊆ {r} := by
    intro y hy
    have hroot := (Polynomial.mem_roots (show mR ≠ 0 from ((minpoly.monic hi).map _).ne_zero)).mp
      (Multiset.mem_toFinset.mp hy)
    exact Finset.mem_singleton.mpr (honly y (by
      change mR.eval y = 0 at hroot
      simpa only [mR, Polynomial.eval_map_algebraMap] using hroot))
  have hcard := Finset.card_le_card subset
  rw [Finset.card_singleton, Multiset.toFinset_card_of_nodup nodup,← sm.natDegree_eq_card_roots] at hcard
  have hdeg : m.natDegree ≤ 1 := by simpa [mR] using hcard
  have pos : 0 < m.natDegree := minpoly.natDegree_pos hi
  have eqm := (minpoly.monic hi).eq_X_add_C (show m.natDegree = 1 by omega)
  have zero : aeval r m = 0 := minpoly.aeval _ _
  change m = X+C (m.coeff 0) at eqm
  -- Rewrite only the occurrence of m on the left of the evaluation.
  have value := congrArg (fun p : ℚ[X] => aeval r p) eqm
  rw [zero, map_add, aeval_X, aeval_C] at value
  refine ⟨-m.coeff 0,?_⟩
  push_cast
  change 0 = r+(m.coeff 0:ℝ) at value
  linarith

end CycleExceptions
