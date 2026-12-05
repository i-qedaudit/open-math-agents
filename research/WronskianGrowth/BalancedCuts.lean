import CotangentRows

/-! Finite interval loads and the explicit double stochastic scaling. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def node (h i : ℕ) : ℝ := -cot (angle h i)

def gap (h r : ℕ) : ℝ := node h (r+1) - node h r

def cut (h r : ℕ) : ℝ :=
  ∑ i ∈ range (r+1), ∑ j ∈ (range h).filter (r < ·), flow h i j

theorem node_diff {h i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < h) :
    node h j - node h i =
      sin (angle h j-angle h i) / (sin (angle h i)*sin (angle h j)) := by
  have a := (sin_angle_pos hi (hij.trans hj)).ne'
  have b := (sin_angle_pos (hi.trans hij) hj).ne'
  rw [node, node, cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_sub]
  field_simp
  ring

theorem node_diff_pos {h i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < h) :
    0 < node h j - node h i := by
  rw [node_diff hi hij hj]
  apply div_pos _ (mul_pos (sin_angle_pos hi (hij.trans hj)) (sin_angle_pos (hi.trans hij) hj))
  rw [show angle h j-angle h i = angle h (j-i) by simp [angle, Nat.cast_sub hij.le, sub_mul]]
  exact sin_angle_pos (by omega) (by omega)

theorem flow_inv_diff {h i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < h) :
    flow h i j = (node h j - node h i)⁻¹ := by
  rw [node_diff hi hij hj, inv_div]
  rfl

theorem gap_pos {h r : ℕ} (hr : 0 < r) (hh : r+1 < h) : 0 < gap h r :=
  node_diff_pos hr (Nat.lt_succ_self _) hh

theorem gap_mul_edge {h r : ℕ} (hr : 0 < r) (hh : r+1 < h) :
    gap h r * edge h r = 1 := by
  have a := (sin_angle_pos hr (show r<h by omega)).ne'
  have b := (sin_angle_pos (by omega : 0<r+1) hh).ne'
  have c : sin (step h) ≠ 0 := by
    simpa [angle] using (sin_angle_pos (by decide : 0<1) (by omega : 1<h)).ne'
  rw [gap, node_diff hr (Nat.lt_succ_self _) hh, angle_succ, add_sub_cancel_left, edge]
  rw [angle_succ] at b ⊢
  field_simp

theorem edge_step {h : ℕ} (hh : 1 < h) (r : ℕ) :
    edge h (r+1) - edge h r = 2 * (sin (angle h (r+1))*cos (angle h (r+1))) := by
  have hs : sin (step h) ≠ 0 := by
    simpa [angle] using (sin_angle_pos (by decide : 0<1) hh).ne'
  have hn : angle h r = angle h (r+1) - step h := by rw [angle_succ]; ring
  unfold edge
  conv_lhs => lhs; arg 1; rhs; rw [angle_succ, sin_add]
  conv_lhs => rhs; arg 1; lhs; rw [hn, sin_sub]
  field_simp
  ring

theorem square_flow_zero (h : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, flow h i j = 0 := by
  have hz : (∑ i ∈ s, ∑ j ∈ s, flow h i j) = -(∑ i ∈ s, ∑ j ∈ s, flow h i j) := by
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => flow_swap h i j))
  linarith

theorem cut_eq_rows {h r : ℕ} (hr : r < h) :
    cut h r = ∑ i ∈ range (r+1), ∑ j ∈ range h, flow h i j := by
  have hs : range (r+1) ⊆ range h := range_mono (by omega)
  have he : (range h).filter (r < ·) = range h \ range (r+1) := by
    ext j
    simp only [mem_filter, mem_range, mem_sdiff]
    omega
  rw [cut, he]
  have heq (i : ℕ) : (∑ j ∈ range h, flow h i j) =
      (∑ j ∈ range h \ range (r+1), flow h i j) + ∑ j ∈ range (r+1), flow h i j :=
    (sum_sdiff hs).symm
  simp_rw [heq, sum_add_distrib, square_flow_zero, add_zero]

theorem cut_balance (n : ℕ) (hn : 0 < n) (r : ℕ) (hr : r < 2*n+1) :
    cut (2*n+1) r = n * edge (2*n+1) r := by
  rw [cut_eq_rows hr]
  rw [sum_congr rfl (fun i hi => flow_row _ i (show i < 2*n+1 from
    lt_of_lt_of_le (mem_range.mp hi) (by omega)))]
  induction r with
  | zero => simp [edge, angle]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    have hs := edge_step (by omega : 1 < 2*n+1) r
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat] at *
    linear_combination -(n : ℝ) * hs

theorem weighted_cut (n r : ℕ) (hn : 0<n) (hr : 0<r) (hh : r+1<2*n+1) :
    gap (2*n+1) r * cut (2*n+1) r = n := by
  rw [cut_balance n hn r (by omega), mul_left_comm, gap_mul_edge hr hh, mul_one]

theorem sum_gaps (h i j : ℕ) (hij : i ≤ j) :
    ∑ r ∈ Ico i j, gap h r = node h j - node h i := by
  exact sum_Ico_sub _ hij

end WronskianGrowth
