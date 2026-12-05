import ProperBlocks
import Mathlib.Analysis.SpecificLimits.Basic

namespace LateGrowing

open Filter Finset
open scoped Topology

noncomputable section

private theorem binomial_two_steps (m k : ℕ) :
    m.choose k * (m-k) * (m-(k+1)) = m.choose (k+2) * (k+1) * (k+2) := by
  rw [← Nat.choose_succ_right_eq m k]
  calc
    _ = (m.choose (k+1) * (m-(k+1))) * (k+1) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq m (k+1)]; ring

theorem scaled_mass_error {A : Finset ℤ} (k : ℕ) (hl : 2*(k+2) ≤ A.card) :
    (A.card : ℝ) * (mass A (k+2) - zeroProbability A (k+2)) ≤
      (252 * 2^k * (k+1 : ℕ) * (k+2 : ℕ) : ℝ) / A.card := by
  let m := A.card
  have hM : (0:ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hC : (0:ℝ) < m.choose (k+2) := by exact_mod_cast Nat.choose_pos (show k+2 ≤ m by dsimp [m]; omega)
  have h₁ : (m:ℝ) ≤ 2 * (m-k : ℕ) := by exact_mod_cast (show m ≤ 2*(m-k) by dsimp [m]; omega)
  have h₂ : (m:ℝ) ≤ 2 * (m-(k+1) : ℕ) := by exact_mod_cast (show m ≤ 2*(m-(k+1)) by dsimp [m]; omega)
  have hprod := mul_le_mul h₁ h₂ hM.le (by positivity)
  have hb : (m.choose k : ℝ) * (m-k : ℕ) * (m-(k+1) : ℕ) =
      (m.choose (k+2) : ℝ) * (k+1 : ℕ) * (k+2 : ℕ) := by
    exact_mod_cast binomial_two_steps m k
  have hsmall : ((badSets A (k+2)).card : ℝ) ≤ (m.choose k : ℝ)*2^k := by
    exact_mod_cast bad_count_bound A k
  have hx := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) (m.choose k))
  have hy : (m:ℝ) * m * m.choose k ≤ 4 * (m.choose (k+2):ℝ) * (k+1:ℕ) * (k+2:ℕ) := by
    linarith only [hx, hb]
  have hn := mul_le_mul_of_nonneg_right hsmall (by positivity : (0:ℝ) ≤ (m:ℝ)*m)
  have hh := mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ (2:ℝ)^k)
  calc
    _ ≤ (m:ℝ) * (63*(badSets A (k+2)).card / m.choose (k+2)) :=
      mul_le_mul_of_nonneg_left (mass_error (A := A) (s := k+2) (by omega)).2 hM.le
    _ ≤ _ := by
      rw [le_div_iff₀ hM, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hC]
      linarith only [hn, hh]

theorem local_weight_limit {A : ℕ → Finset ℤ} (hm : Tendsto (fun n => (A n).card) atTop atTop)
    (s : ℕ) (hs : 0 < s) {d : ℝ}
    (hp : Tendsto (fun n => ((A n).card : ℝ)*zeroProbability (A n) s) atTop (𝓝 d)) :
    Tendsto (fun n => ((A n).card : ℝ)*mass (A n) s) atTop (𝓝 d) := by
  have errorLimit : Tendsto (fun n => ((A n).card : ℝ)*(mass (A n) s - zeroProbability (A n) s))
      atTop (𝓝 0) := by
    cases s with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        have he (n : ℕ) : mass (A n) 1 - zeroProbability (A n) 1 = 0 := by
          obtain ⟨h0, h1⟩ := mass_error (A := A n) (s := 1) (by decide)
          simpa [bad_singleton] using le_antisymm (by simpa [bad_singleton] using h1) h0
        simp [he]
      | succ k =>
        have hdiv := (tendsto_const_div_atTop_nhds_zero_nat
          (252 * 2^k * (k+1 : ℕ) * (k+2 : ℕ) : ℝ)).comp hm
        apply squeeze_zero' (Filter.Eventually.of_forall (fun n =>
          mul_nonneg (Nat.cast_nonneg _) (mass_error (A := A n) (s := k+2) (by omega)).1)) _ hdiv
        filter_upwards [hm.eventually_ge_atTop (2*(k+2))] with n hn
        exact scaled_mass_error k hn
  convert! hp.add errorLimit using 1
  · funext n
    ring
  · simp

end

end LateGrowing
