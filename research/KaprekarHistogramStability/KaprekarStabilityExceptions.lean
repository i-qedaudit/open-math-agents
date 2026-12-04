import KaprekarStabilitySecond
import KaprekarStabilityFour

/-! Sharp exceptional thresholds, including the finite decimal endpoint evaluations. -/
namespace KaprekarStabilityExceptions
open KaprekarBoundaryWidth KaprekarLevelFormula KaprekarStabilityEvaluation KaprekarStabilitySecond
open KaprekarStabilityFour

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem decimal {v t : ℕ} (hv : 2≤v) : agreesFrom 10 v t ↔ v≤t := by
  constructor
  · intro h
    by_contra! early
    have eq := h (v-1) (by omega)
    by_cases large : 5≤v
    · have e := second_discrepancy 10 large
      rw [eq,sub_self,show secondError 10=-2 by decide +kernel] at e
      norm_num at e
    · rw [eval_width] at eq
      have no : evaluated 10 v (((v-1:ℕ):ℚ)-2)≠(formula 10 (v-1) v:ℚ) := by
        interval_cases v <;> decide +kernel
      exact no eq
  · intro fit m hm
    exact exceptional (Or.inr rfl) hv m (by omega)

theorem four_two {t : ℕ} : agreesFrom 4 2 t ↔ 2≤t := by
  constructor
  · intro h; by_contra! early
    have e := h 1 (by omega)
    rw [eval_width] at e
    exact (by decide +kernel : evaluated 4 2 ((1:ℚ)-2)≠(formula 4 1 2:ℚ)) e
  · intro fit m hm
    exact exceptional (Or.inl rfl) (by decide) m (by omega)

theorem four_three {t : ℕ} : agreesFrom 4 3 t ↔ 1≤t := by
  constructor
  · intro h; by_contra! early
    have e := h 0 (by omega)
    rw [eval_width] at e
    exact (by decide +kernel : evaluated 4 3 ((0:ℚ)-2)≠(formula 4 0 3:ℚ)) e
  · intro fit m hm
    by_cases wide : 3≤ m
    · exact exceptional (Or.inl rfl) (by decide) m wide
    · rw [eval_width]
      have low : 1≤ m := by omega
      interval_cases m <;> decide +kernel

end KaprekarStabilityExceptions
