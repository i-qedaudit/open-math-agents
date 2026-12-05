import Discrepancy
import Mathlib.Analysis.SpecificLimits.Basic

/-! Transfer a unit-lag limit to the lagged sequence and its crossing density. -/

namespace NestedPlatt
open Filter
open scoped Topology

theorem bounded_div_vanishes {g : ℕ → ℝ} (C : ℝ) (h : ∀ n, |g n| ≤ C) :
    Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards with n
  have hd : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Real.dist_eq, sub_zero, abs_div, hd]
  exact div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n)

theorem quotient_weight {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (k : ℝ) * (n / k : ℕ) / n) atTop (𝓝 1) := by
  have h := bounded_div_vanishes (g := fun n => (n % k : ℕ)) (k : ℝ) (by
    intro n
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Nat.mod_lt n hk).le)
  have hl := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub h
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (k : ℝ) * (n / k : ℕ) + (n % k : ℕ) = n := by exact_mod_cast Nat.div_add_mod n k
  field_simp [hp]
  linarith

theorem unit_deviation_ratio (d : ℕ) {k : ℕ} (hk : 0 < k) {α : ℝ}
    (hF : Tendsto (fun q : ℕ => (F d q : ℝ) / q) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => (k : ℝ) * ((F d (n / k) : ℝ) - α * (n / k : ℕ)) / n)
      atTop (𝓝 0) := by
  have hd := hF.comp (Nat.tendsto_div_const_atTop (Nat.ne_of_gt hk))
  have h := (hd.sub_const α).mul (quotient_weight hk)
  rw [sub_self, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hq : 0 < n / k := (Nat.le_div_iff_mul_le hk).2 (by simpa using hn)
  have hqn : ((n / k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp [Function.comp_def]
  field_simp [hqn]

theorem sequence_density (d : ℕ) {k : ℕ} (hk : 0 < k) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hF : Tendsto (fun q : ℕ => (F d q : ℝ) / q) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => (seq d k n : ℝ) / n) atTop (𝓝 α) := by
  let e (n : ℕ) : ℝ := (seq d k n : ℝ) - α*n -
    k * ((F d (n/k) : ℝ) - α * (n/k : ℕ))
  have he : ∀ n, |e n| ≤ k := by
    intro n
    have hr := Nat.mod_lt n hk
    have h := sequence_deviation d (q := n/k) hr h0 h1
    have hcast : (k : ℝ) * (n/k : ℕ) + (n%k : ℕ) = n := by exact_mod_cast Nat.div_add_mod n k
    rw [Nat.div_add_mod, hcast] at h
    exact h.trans (by exact_mod_cast hr.le)
  have h := (tendsto_const_nhds (x := α) (f := atTop (α := ℕ))).add
    ((bounded_div_vanishes _ he).add (unit_deviation_ratio d hk hF))
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [e]
  field_simp [hp]
  ring

theorem crossing_density (d : ℕ) {k : ℕ} (hk : 0 < k) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hF : Tendsto (fun q : ℕ => (F d q : ℝ) / q) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => (pairCount (seq d k) n : ℝ) / n)
      atTop (𝓝 ((k - 1 : ℕ) * (1 - α))) := by
  let c : ℝ := (k - 1 : ℕ)
  let e (n : ℕ) : ℝ := (pairCount (seq d k) n : ℝ) - c*(1-α)*n +
    k*c*((F d (n/k) : ℝ) - α * (n/k : ℕ))
  have he : ∀ n, |e n| ≤ k*c := by
    intro n
    have h := crossing_deviation d (q := n/k) (Nat.mod_lt n hk) h0 h1
    have hcast : (k : ℝ) * (n/k : ℕ) + (n%k : ℕ) = n := by exact_mod_cast Nat.div_add_mod n k
    rw [Nat.div_add_mod, hcast] at h
    exact h
  have h := (tendsto_const_nhds (x := c*(1-α)) (f := atTop (α := ℕ))).add
    ((bounded_div_vanishes _ he).sub ((unit_deviation_ratio d hk hF).const_mul c))
  rw [mul_zero, sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [e]
  field_simp [hp]
  ring

end NestedPlatt
