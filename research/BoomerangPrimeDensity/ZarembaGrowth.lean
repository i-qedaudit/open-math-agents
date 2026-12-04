import BoomerangGrowth

/-! A sharper estimate for the dilation of a short returning word at a large denominator. -/
namespace ZarembaGrowth
open BoomerangWalk BoomerangGrowth

theorem quarter_bound {n : ℕ} (large : 100 ≤ n) :
    (4 / 7 : ℝ) ≤ factor n ^ n := by
  let m := (n + 3) / 4
  have pn : 0 < n := by omega
  have hn : (100 : ℝ) ≤ n := by exact_mod_cast large
  have hm : 4 * m ≤ n + 3 := by dsimp [m]; omega
  have hn4 : n ≤ m * 4 := by dsimp [m]; omega
  have hr : (4 : ℝ) * m ≤ n + 3 := by exact_mod_cast hm
  obtain ⟨pos, small⟩ := factor_bounds pn
  have rate : (m : ℝ) / (2 * n) ≤ 13 / 100 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
    linarith
  have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ factor n) m
  have linear : 1 + (m : ℝ) * (factor n - 1) = 1 - m / (2 * (n : ℝ)) := by
    unfold factor
    ring
  rw [linear] at bern
  have power : (87 / 100 : ℝ) ^ 4 ≤ (factor n ^ m) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith : (87 / 100 : ℝ) ≤ factor n ^ m) 4
  rw [← pow_mul] at power
  exact (show (4 / 7 : ℝ) ≤ (87 / 100 : ℝ) ^ 4 by norm_num).trans
    (power.trans (pow_le_pow_of_le_one pos.le small.le hn4))

theorem scale_lt {n C : ℕ} (large : 100 ≤ n) {rs : List ℕ} (short : rs.sum < n * C)
    (ret : (state n rs).1 = (state n rs).2) : (state n rs).1 < (7 / 4 : ℚ) ^ C := by
  have hn : 0 < n := by omega
  let v := state n rs
  have a := (state_ge_one n rs).1
  have ret' : state n rs = (v.1, v.1) := Prod.ext rfl ret.symm
  have bound := radius_path hn rs
  rw [ret', diagonal _ (by change 0 ≤ (state n rs).1; linarith)] at bound
  have initial : 0 < size (1, 1) := radius_pos (by norm_num)
  have sc : factor n ^ rs.sum * (v.1 : ℝ) ≤ 1 := by
    rw [← mul_assoc] at bound
    exact le_of_mul_le_mul_right (by simpa using bound : _ ≤ 1 * size (1, 1)) initial
  obtain ⟨pos, less⟩ := factor_bounds hn
  have strict := pow_lt_pow_right_of_lt_one₀ pos less short
  have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 7) (quarter_bound large) C
  rw [← pow_mul] at power
  have le := power.trans_lt strict
  have vp : 0 < (v.1 : ℝ) := by exact_mod_cast (by linarith : 0 < (state n rs).1)
  have h := (mul_lt_mul_of_pos_right le vp).trans_le sc
  have cancel : ((4 / 7 : ℝ) ^ C) * ((7 / 4 : ℝ) ^ C) = 1 := by rw [← mul_pow]; norm_num
  have goal : (v.1 : ℝ) < (7 / 4 : ℝ) ^ C := by
    apply lt_of_mul_lt_mul_left (a := (4 / 7 : ℝ) ^ C) _ (by positivity)
    rwa [cancel]
  change v.1 < (7 / 4 : ℚ) ^ C
  apply (Rat.cast_lt (K := ℝ)).mp
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using goal

end ZarembaGrowth
