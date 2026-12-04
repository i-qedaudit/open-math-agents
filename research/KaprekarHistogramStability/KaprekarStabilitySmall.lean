import KaprekarStabilityEvaluation
import KaprekarLevelExamples

/-! Thresholds in binary and ternary subtraction, including impossible class sizes. -/
namespace KaprekarStabilitySmall
open Polynomial KaprekarMomentPolynomial KaprekarBoundaryWidth KaprekarStabilityEvaluation KaprekarLevelFormula

theorem binary {v t : ℕ} (hv : 1≤v) : agreesFrom 2 v t := by
  let q : ℚ[X] := if v=1 then X+1 else 0
  have every (m : ℕ) : q.eval (m:ℚ)=(formula 2 m v:ℚ) := by
    rw [KaprekarLevelExamples.binary]
    by_cases e : v=1 <;> simp [q,e]
  intro m _
  exact (extrapolate (t:=0) hv q (fun k _ => every k) m).trans (every m)

noncomputable def ternaryPoly (v : ℕ) : ℚ[X] :=
  if v=1 then C 3+(choosePoly 0 2).comp (X-C 2) else if v=2 then C 2*(X-C 2) else if v=3 then 1 else 0

theorem ternary_tail (v : ℕ) {m : ℕ} (hm : 2≤ m) :
    (ternaryPoly v).eval (m:ℚ)=(formula 3 m v:ℚ) := by
  rw [KaprekarLevelExamples.ternary,if_neg (by omega : m≠0),if_neg (by omega : m≠1)]
  have eq : (m:ℚ)-2=((m-2:ℕ):ℚ) := by rw [Nat.cast_sub hm,Nat.cast_ofNat]
  by_cases one : v=1
  · simp [ternaryPoly,one,eq,choose_eval]
  · by_cases two : v=2
    · simp [ternaryPoly,two,eq]
    · by_cases three : v=3 <;> simp [ternaryPoly,one,two,three]

theorem ternary {v t : ℕ} (hv : 1≤v) :
    agreesFrom 3 v t ↔ (if v≤3 then 2 else 0)≤t := by
  have all (m : ℕ) : atWidth 3 v m=(ternaryPoly v).eval (m:ℚ) :=
    extrapolate hv _ (fun _ hm => ternary_tail _ hm) m
  by_cases small : v≤3
  · rw [if_pos small]
    constructor
    · intro h; by_contra! early
      have eq := h 1 (by omega)
      rw [eval_width] at eq
      have no : evaluated 3 v ((1:ℚ)-2)≠(formula 3 1 v:ℚ) := by interval_cases v <;> decide +kernel
      exact no eq
    · intro fit m hm
      exact (all m).trans (ternary_tail _ (by omega))
  · rw [if_neg small]
    constructor
    · intro _; omega
    · intro _ m _
      rw [all,KaprekarLevelExamples.ternary]
      have one : v≠1 := by omega
      have two : v≠2 := by omega
      have three : v≠3 := by omega
      simp [ternaryPoly,one,two,three]

end KaprekarStabilitySmall
