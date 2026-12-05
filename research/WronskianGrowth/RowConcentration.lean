import CapacityMinimum

/-! Pointwise control of interval probabilities by their length and distances to the endpoints. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def depth (h a : ℕ) : ℕ := min a (h-a)

def gapDepth (h a : ℕ) : ℕ := min a (h-1-a)

theorem sine_bounds {h a : ℕ} (hh : 0<h) (ha : a≤h) :
    2 * (depth h a : ℝ) ≤ h * sin (angle h a) ∧
    h * sin (angle h a) ≤ π * depth h a := by
  let d := depth h a
  have hmov : sin (angle h a) = sin (angle h d) := by
    dsimp [d,depth]
    rcases le_total a (h-a) with h₁|h₂
    · rw [min_eq_left h₁]
    · rw [min_eq_right h₂]
      have he : angle h (h-a) = π-angle h a := by
        rw [← angle_self h hh]
        simp [angle, Nat.cast_sub ha, sub_mul]
      rw [he, sin_pi_sub]
  have h2 : 2*d ≤ h := by dsimp [d,depth]; omega
  have hR : (0 : ℝ)<h := by exact_mod_cast hh
  have hd : 0 ≤ angle h d := by unfold angle step; positivity
  have hl : angle h d ≤ π/2 := by
    have hh2 : 2*(d : ℝ) ≤ h := by exact_mod_cast h2
    unfold angle step
    rw [← mul_div_assoc, div_le_div_iff₀ hR (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hh2 pi_pos.le]
  have lo := mul_le_sin hd hl
  have up := sin_le hd
  have e₁ : (h : ℝ)*(2/π * angle h d) = 2*d := by
    unfold angle step
    field_simp [pi_ne_zero]
  have e₂ : (h : ℝ)*angle h d = π*d := by
    unfold angle step
    field_simp
  rw [hmov]
  exact ⟨e₁ ▸ mul_le_mul_of_nonneg_left lo hR.le, e₂ ▸ mul_le_mul_of_nonneg_left up hR.le⟩

theorem gap_formula {h r : ℕ} (hr : 0<r) (hh : r+1<h) :
    gap h r = sin (step h) / (sin (angle h r)*sin (angle h (r+1))) := by
  rw [gap, node_diff hr (by omega) hh]
  simp only [angle_succ, add_sub_cancel_left]

theorem nearby_gap {h r s d : ℕ} (hr : 0<r) (hrh : r+1<h) (hs : 0<s) (hsh : s+1<h)
    (hmin : d ≤ gapDepth h r) (hmax : gapDepth h s+1 ≤ 2*d) :
    gap h r ≤ π^2 * gap h s := by
  have hh : (0 : ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have comp (a b : ℕ) (ha : a≤h) (hb : b≤h)
      (hu : depth h a ≤ 2*d) (hl : d ≤ depth h b) :
      sin (angle h a) ≤ π * sin (angle h b) := by
    have hupper := (sine_bounds (by omega : 0<h) ha).2
    have hlower := (sine_bounds (by omega : 0<h) hb).1
    have u : (depth h a : ℝ) ≤ 2*d := by exact_mod_cast hu
    have v : (d : ℝ) ≤ depth h b := by exact_mod_cast hl
    apply le_of_mul_le_mul_left (a := (h : ℝ)) _ hh
    calc
      _ ≤ π * depth h a := hupper
      _ ≤ π * (2*d) := mul_le_mul_of_nonneg_left u pi_pos.le
      _ ≤ π * (2*depth h b) := by gcongr
      _ ≤ π * (h*sin (angle h b)) := mul_le_mul_of_nonneg_left hlower pi_pos.le
      _ = _ := by ring
  dsimp [gapDepth] at hmin hmax
  have x := comp s r (by omega) (by omega) (by unfold depth; omega) (by unfold depth; omega)
  have y := comp (s+1) (r+1) (by omega) (by omega) (by unfold depth; omega) (by unfold depth; omega)
  have xp := sin_angle_pos hr (by omega : r<h)
  have yp := sin_angle_pos (by omega : 0<r+1) hrh
  have xs := sin_angle_pos hs (by omega : s<h)
  have ys := sin_angle_pos (by omega : 0<s+1) hsh
  have tpos : 0 < sin (step h) := by
    simpa [angle] using sin_angle_pos (h := h) (by decide : 0<1) (by omega)
  have xy := mul_le_mul x y ys.le (mul_nonneg pi_pos.le xp.le)
  rw [gap_formula hr hrh, gap_formula hs hsh, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos xp yp) (mul_pos xs ys)]
  nlinarith only [mul_le_mul_of_nonneg_left xy tpos.le]

def shortLength (h i j : ℕ) : ℕ := min (min i (h-j)) (j-i)

theorem row_probability_bound {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) (r : ℕ) :
    rowWeight h p r ≤ π^2 / (shortLength h p.1 p.2 : ℝ) := by
  rcases p with ⟨i,j⟩
  obtain ⟨hi,hij,hj⟩ := mem_rows.mp hp
  change 0 < i at hi
  change i < j at hij
  change j < h at hj
  let D := min i (h-j)
  let K := shortLength h i j
  have hD : 0<D := by dsimp [D]; omega
  have hK : 0<K ∧ K≤D ∧ K≤j-i := by dsimp [K,shortLength,D]; omega
  let a := if i≤h-j then i else j-K
  have subset' : Ico a (a+K) ⊆ Ico i j := by
    intro s hs
    have := mem_Ico.mp hs
    apply mem_Ico.mpr
    dsimp [a] at *
    split_ifs at * <;> omega
  have depth' (s : ℕ) (hs : s ∈ Ico a (a+K)) : gapDepth h s+1 ≤ 2*D := by
    have := mem_Ico.mp hs
    dsimp [gapDepth,D,a] at *
    split_ifs at * <;> omega
  have hKR : (0 : ℝ)<K := by exact_mod_cast hK.1
  rw [rowWeight]
  change (if i≤r ∧ r<j then _ else _) ≤ π^2 / K
  split_ifs with hr
  · have hmin : D ≤ gapDepth h r := by dsimp [D,gapDepth]; omega
    have each (s : ℕ) (hs : s ∈ Ico a (a+K)) : gap h r ≤ π^2 * gap h s := by
      have := mem_Ico.mp (subset' hs)
      exact nearby_gap (by omega) (by omega) (by omega) (by omega) hmin (depth' s hs)
    have sums := sum_le_sum each
    rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, ← mul_sum] at sums
    have sub := sum_le_sum_of_subset_of_nonneg subset' (f := gap h) (fun s hs _ => by
      have := mem_Ico.mp hs
      exact (gap_pos (by omega) (by omega)).le)
    rw [sum_gaps h i j hij.le] at sub
    rw [flow_inv_diff hi hij hj, ← div_eq_mul_inv, div_le_div_iff₀ (node_diff_pos hi hij hj) hKR]
    nlinarith only [sums.trans (mul_le_mul_of_nonneg_left sub (sq_nonneg π))]
  · exact div_nonneg (sq_nonneg π) hKR.le

end WronskianGrowth
