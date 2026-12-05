import PartitionCounts

open Filter Real
open scoped Topology

namespace CoprimeParts

private theorem log_saving {r : ℝ} (hr : r < 1/2) :
    ∀ᶠ n : ℕ in atTop, 5 * (n : ℝ)^r * log n ≤ log 2 / 4 * sqrt n := by
  have htwo : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (show 0 < 1/2-r by linarith)).bound
    (show 0 < log 2 / 20 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 2] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ : (0 : ℝ) < n := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn'),
    abs_of_nonneg (rpow_nonneg hn₀.le _)] at h
  calc
    _ ≤ 5 * (n : ℝ)^r * (log 2 / 20 * n^(1/2-r)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = log 2 / 4 * ((n : ℝ)^r * n^(1/2-r)) := by ring
    _ = _ := by rw [← rpow_add hn₀, show r + (1/2-r) = 1/2 by ring, ← sqrt_eq_rpow]

private theorem cutoff {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∃ H : ℕ, (n : ℝ)^r ≤ 2*H ∧ 0 < H ∧
      ((((n+1)^2)^H : ℕ) : ℝ) * (n : ℝ)^r ≤ partitions n := by
  have hpow := ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [log_saving hr', hpow, eventually_ge_atTop 16] with n hlog hpow hn
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  change (2 : ℝ) ≤ (n : ℝ)^r at hpow
  let H := ⌊(n : ℝ)^r⌋₊
  let m := ⌊sqrt n / 2⌋₊
  have hH : (H : ℝ) ≤ (n : ℝ)^r := Nat.floor_le (by positivity)
  have hH' : (n : ℝ)^r < H+1 := Nat.lt_floor_add_one _
  have hm : (m : ℝ) ≤ sqrt n / 2 := Nat.floor_le (by positivity)
  have hm' : sqrt n / 2 < m+1 := Nat.lt_floor_add_one _
  have hsq := sq_sqrt hn₀.le
  have hroot : 4 ≤ sqrt n := by nlinarith [sqrt_nonneg (n : ℝ)]
  have hmlo : sqrt n / 4 ≤ m := by linarith
  have hfit : m*(m+1) ≤ n := by
    have h : (m : ℝ)*((m : ℝ)+1) ≤ (sqrt n)*(sqrt n) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (sqrt_nonneg _)
    exact_mod_cast (by nlinarith : (m : ℝ)*((m : ℝ)+1) ≤ (n : ℝ))
  refine ⟨H, by linarith, Nat.cast_pos.mp (by linarith : (0 : ℝ) < H), ?_⟩
  have hlogn := log_nonneg hn₁
  have hlplus : log ((n : ℝ)+1) ≤ 2*log n := by
    calc
      _ ≤ log ((n : ℝ)^2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_pow]; norm_num
  have htwo : (0 : ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hh : 2*(H : ℝ)*log ((n : ℝ)+1) ≤ 4*(n : ℝ)^r*log n := calc
    _ ≤ (2*(n : ℝ)^r)*(2*log n) := mul_le_mul (by linarith) hlplus
      (log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring
  have hh' := mul_le_mul_of_nonneg_right (show r ≤ (n : ℝ)^r by linarith) hlogn
  have hl : log (((((n+1)^2)^H : ℕ) : ℝ) * (n : ℝ)^r) ≤ log ((2 : ℝ)^m) := by
    push_cast
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_rpow hn₀, log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmlo htwo]
  have hb := (log_le_log_iff (by positivity) (by positivity)).1 hl
  exact hb.trans (by exact_mod_cast many_partitions n m hfit)

theorem partitions_pos (n : ℕ) : 0 < partitions n := Fintype.card_pos

/-- The fraction of partitions containing no two is at most five times n to the power -r
eventually, for every positive r below one half. -/
theorem base_saving {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Base n) : ℝ) * (n : ℝ)^r ≤ 5 * partitions n := by
  filter_upwards [cutoff hr hr'] with n h
  obtain ⟨H,hH,hpos,hs⟩ := h
  have hf : (H : ℝ) * Fintype.card (Base n) ≤ (H : ℝ) * ((((n+1)^2)^H : ℕ) : ℝ) +
      2 * partitions n := by exact_mod_cast base_count_bound n H
  have hpos' : (0 : ℝ) < H := by exact_mod_cast hpos
  apply le_of_mul_le_mul_left (a := (H : ℝ)) _ hpos'
  calc
    _ = ((H : ℝ) * Fintype.card (Base n)) * (n : ℝ)^r := by ring
    _ ≤ ((H : ℝ) * ((((n+1)^2)^H : ℕ) : ℝ) + 2 * partitions n) * (n : ℝ)^r :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs hpos'.le,
        mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) (partitions n))]

end CoprimeParts
