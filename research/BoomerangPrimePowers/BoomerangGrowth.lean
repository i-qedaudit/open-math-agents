import BoomerangWalk

/-! Bounding the scale gained in a given number of fractional additions. -/
namespace BoomerangGrowth
open BoomerangWalk

noncomputable def radius (a b : ℝ) := Real.sqrt (a ^ 2 + b ^ 2)
noncomputable def size (v : Pair) := radius (v.1 : ℝ) (v.2 : ℝ)

theorem radius_sq (a b : ℝ) : radius a b ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
theorem radius_nonneg (a b : ℝ) : 0 ≤ radius a b := Real.sqrt_nonneg _
theorem radius_pos {a b : ℝ} (pos : 0 < b) : 0 < radius a b :=
  Real.sqrt_pos.mpr (by positivity)

/-- The radius increase in one shear is at most half the shear times the final radius. -/
theorem shear {a b t : ℝ} (pa : 0 ≤ a) (pb : 0 < b) (pt : 0 ≤ t) :
    (1 - t / 2) * radius (a + t * b) b ≤ radius a b := by
  let A := a + t * b
  let u := radius a b
  let v := radius A b
  have uu : u ^ 2 = a ^ 2 + b ^ 2 := radius_sq _ _
  have vv : v ^ 2 = A ^ 2 + b ^ 2 := radius_sq _ _
  have pu : 0 < u := radius_pos pb
  have pv : 0 < v := radius_pos pb
  have ha : a ≤ A := by dsimp [A]; exact le_add_of_nonneg_right (mul_nonneg pt pb.le)
  have uv : u ≤ v := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ A + a)]
  have bound : b * (A + a) ≤ v * u := by
    have square : (v * u) ^ 2 - (b * (A + a)) ^ 2 = (A * a - b ^ 2) ^ 2 := by rw [mul_pow, vv, uu]; ring
    by_contra! bad
    have h := mul_pos (sub_pos.mpr bad) (by nlinarith [mul_pos pv pu] : 0 < b * (A + a) + v * u)
    nlinarith only [square, h, sq_nonneg (A * a - b ^ 2)]
  have diff : (v - u) * (v + u) = t * (b * (A + a)) := by dsimp [A] at vv ⊢; nlinarith only [vv, uu]
  have b1 := mul_le_mul_of_nonneg_left bound pt
  have b2 := mul_nonneg (sub_nonneg.mpr uv) (sub_nonneg.mpr uv)
  change (1 - t / 2) * v ≤ u
  by_contra! h
  have bad : t * v < 2 * (v - u) := by linarith
  have bad' := mul_lt_mul_of_pos_right bad pu
  nlinarith only [diff, b1, b2, bad']

noncomputable def factor (n : ℕ) : ℝ := 1 - 1 / (2 * (n : ℝ))

theorem factor_bounds {n : ℕ} (hn : 0 < n) : 0 < factor n ∧ factor n < 1 := by
  have p : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have t : (0 : ℝ) < 2 * n := by positivity
  unfold factor
  constructor
  · have l : (1 : ℝ) / (2 * n) < 1 := (div_lt_one t).mpr (by linarith)
    linarith
  · exact sub_lt_self _ (one_div_pos.mpr t)

theorem radius_block {n : ℕ} (hn : 0 < n) (r : ℕ) {v : Pair} (x : 0 < v.1) (y : 0 < v.2) :
    factor n ^ r * size (tilt ((r : ℚ) / n) v) ≤ size v := by
  induction r with
  | zero => simp [size, radius, tilt, add_comm]
  | succ r ih =>
    let B : ℝ := v.1
    let A : ℝ := (r : ℝ) / n * B + (v.2 : ℝ)
    have pb : 0 < B := by dsimp [B]; exact_mod_cast x
    have pa : 0 ≤ A := by dsimp [A]; positivity
    have t : (0 : ℝ) ≤ 1 / n := by positivity
    have h := shear pa pb t
    have coeff : 1 - (1 / (n : ℝ)) / 2 = factor n := by unfold factor; ring
    rw [coeff] at h
    have form : A + (1 / (n : ℝ)) * B = ((r : ℝ) + 1) / n * B + (v.2 : ℝ) := by dsimp [A]; ring
    rw [form] at h
    have step : factor n * size (tilt (((r + 1 : ℕ) : ℚ) / n) v) ≤ size (tilt ((r : ℚ) / n) v) := by
      simpa only [size, tilt, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Nat.cast_add,
        Nat.cast_one, Rat.cast_one, A, B] using h
    calc factor n ^ (r + 1) * size (tilt (((r + 1 : ℕ) : ℚ) / n) v) =
          factor n ^ r * (factor n * size (tilt (((r + 1 : ℕ) : ℚ) / n) v)) := by rw [pow_succ, mul_assoc]
         _ ≤ _ := (mul_le_mul_of_nonneg_left step (pow_nonneg (factor_bounds hn).1.le _)).trans ih

theorem radius_path {n : ℕ} (hn : 0 < n) (rs : List ℕ) :
    factor n ^ rs.sum * size (state n rs) ≤ size (1, 1) := by
  induction rs with
  | nil => simp [state]
  | cons r rs ih =>
    obtain ⟨a, b⟩ := state_ge_one n rs
    have h := radius_block hn r (by linarith : 0 < (state n rs).1) (by linarith : 0 < (state n rs).2)
    rw [List.sum_cons, add_comm, pow_add, state, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (factor_bounds hn).1.le _)).trans ih

theorem bernoulli {n : ℕ} (hn : 0 < n) : (1 : ℝ) / 2 ≤ factor n ^ n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have low := (factor_bounds hn).1
  have b := one_add_mul_sub_le_pow (by linarith : -1 ≤ factor n) n
  have e : 1 + (n : ℝ) * (factor n - 1) = 1 / 2 := by unfold factor; field_simp; ring
  rwa [e] at b

theorem diagonal (a : ℚ) (pa : 0 ≤ a) : size (a, a) = (a : ℝ) * size (1, 1) := by
  have p : (0 : ℝ) ≤ a := by exact_mod_cast pa
  have h : (a : ℝ) ^ 2 + (a : ℝ) ^ 2 = (a : ℝ) ^ 2 * (1 ^ 2 + 1 ^ 2) := by ring
  simp only [size, radius, Rat.cast_one, h, Real.sqrt_mul (sq_nonneg (a : ℝ)),
    Real.sqrt_sq (x := (a : ℝ)) p]

/-- Fewer than nC additions allow a common coordinate strictly below 2 to the power C. -/
theorem scale_lt {n C : ℕ} (hn : 0 < n) {rs : List ℕ} (short : rs.sum < n * C)
    (ret : (state n rs).1 = (state n rs).2) : (state n rs).1 < (2 : ℚ) ^ C := by
  let v := state n rs
  have a := (state_ge_one n rs).1
  have ret' : state n rs = (v.1, v.1) := Prod.ext rfl ret.symm
  have bound := radius_path hn rs
  rw [ret', diagonal _ (by change 0 ≤ (state n rs).1; linarith)] at bound
  have initial : 0 < size (1, 1) := radius_pos (by norm_num)
  have sc : factor n ^ rs.sum * (v.1 : ℝ) ≤ 1 := by
    rw [← mul_assoc] at bound
    exact (le_of_mul_le_mul_right (by simpa using bound : _ ≤ 1 * size (1, 1)) initial)
  obtain ⟨pos, less⟩ := factor_bounds hn
  have strict := pow_lt_pow_right_of_lt_one₀ pos less short
  have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (bernoulli hn) C
  rw [← pow_mul] at power
  have le : (1 / 2 : ℝ) ^ C < factor n ^ rs.sum := power.trans_lt strict
  have vp : 0 < (v.1 : ℝ) := by exact_mod_cast (by linarith : 0 < (state n rs).1)
  have h := (mul_lt_mul_of_pos_right le vp).trans_le sc
  rw [div_pow, one_pow, one_div, ← div_eq_inv_mul] at h
  exact_mod_cast (div_lt_one (by positivity : 0 < (2 : ℝ) ^ C)).mp h

end BoomerangGrowth
