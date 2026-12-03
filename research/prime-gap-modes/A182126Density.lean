import A182126Histogram
import Mathlib.NumberTheory.Chebyshev

/-! The exceptional indices have natural density zero, unconditionally. -/

namespace A182126Wraps
open Asymptotics Filter Real OeisA182126
open scoped Topology

theorem sqrt_littleO_primeCounting :
    (fun n : ℕ => Real.sqrt (n : ℝ)) =o[atTop] (fun n : ℕ => (n.primeCounting : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by simp) tendsto_natCast_atTop_atTop
  have hpow := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < c * (Real.log 2/2) by positivity)
  have hid := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2/4 by positivity)
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpow,
    ht.eventually hid] with n hn ha hb
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (n:ℝ)‖ ≤ c * (Real.log 2/2) * ‖(n:ℝ)^(1/2:ℝ)‖ at ha
  rw [← Real.sqrt_eq_rpow, norm_of_nonneg hlog.le, norm_of_nonneg (Real.sqrt_nonneg _)] at ha
  change ‖Real.log ((n:ℝ)+1)‖ ≤ Real.log 2/4 * ‖(n:ℝ)+1‖ at hb
  rw [norm_of_nonneg (Real.log_nonneg (by linarith)), norm_of_nonneg (by linarith)] at hb
  have hcheb := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge n)
  have hhalf : (n:ℝ)*(Real.log 2/2) ≤ (n.primeCounting:ℝ)*Real.log n := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) h2.le]
  change ‖Real.sqrt (n:ℝ)‖ ≤ c * ‖(n.primeCounting:ℝ)‖
  rw [norm_of_nonneg (Real.sqrt_nonneg _), norm_of_nonneg (by positivity)]
  apply (mul_le_mul_iff_left₀ hlog).mp
  calc
    Real.sqrt n * Real.log n ≤ Real.sqrt n * (c*(Real.log 2/2) * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)
    _ = c*(Real.log 2/2) * (Real.sqrt n)^2 := by ring
    _ = c*((n:ℝ)*(Real.log 2/2)) := by rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ c*((n.primeCounting:ℝ)*Real.log n) := mul_le_mul_of_nonneg_left hhalf hc.le
    _ = c*(n.primeCounting:ℝ)*Real.log n := by ring

theorem count_last_prime (x : ℕ) : (prime (x+2)).primeCounting = x+2 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (x+1)+1) = x+2
  simp [Nat.count_succ, Nat.prime_nth_prime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

theorem sqrt_last_littleO :
    (fun x : ℕ => Real.sqrt (prime (x+2))) =o[atTop] (fun x : ℕ => (x:ℝ)) := by
  have ht : Tendsto (fun x => prime (x+2)) atTop atTop :=
    tendsto_atTop_mono (f := fun x : ℕ => x)
      (fun x => (show x ≤ (x+1)+2 by omega).trans (Nat.add_two_le_nth_prime (x+1))) tendsto_id
  have h := sqrt_littleO_primeCounting.comp_tendsto ht
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 1, h.bound (show 0 < c/3 by positivity)] with x hx hb
  change ‖Real.sqrt (prime (x+2))‖ ≤ c/3 * ‖((prime (x+2)).primeCounting:ℝ)‖ at hb
  rw [count_last_prime, Nat.cast_add, Nat.cast_ofNat, norm_of_nonneg (show 0 ≤ (x:ℝ)+2 by positivity)] at hb
  rw [norm_of_nonneg (Nat.cast_nonneg x)]
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx')]

theorem wrap_density_zero :
    (fun x : ℕ => ((wraps x).card : ℝ)) =o[atTop] (fun x : ℕ => (x:ℝ)) := by
  apply IsBigO.trans_isLittleO (g := fun x : ℕ => Real.sqrt (prime (x+2))) _ sqrt_last_littleO
  refine isBigO_iff.mpr ⟨4, Filter.Eventually.of_forall (fun x => ?_)⟩
  simpa only [norm_of_nonneg (Nat.cast_nonneg _), norm_of_nonneg (Real.sqrt_nonneg _)] using rare_wraps x

end A182126Wraps
