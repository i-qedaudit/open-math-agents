import BalancedCuts

/-! A rectangular matrix of interval choices with row sum one and column sum n. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def rows (h : ℕ) : Finset (ℕ × ℕ) :=
  (range h ×ˢ range h).filter (fun p => 0 < p.1 ∧ p.1 < p.2)

def positions (h : ℕ) : Finset ℕ := Ico 1 (h-1)

def rowWeight (h : ℕ) (p : ℕ × ℕ) (r : ℕ) : ℝ :=
  if p.1 ≤ r ∧ r < p.2 then gap h r * flow h p.1 p.2 else 0

theorem mem_rows {h : ℕ} {p : ℕ × ℕ} :
    p ∈ rows h ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < h := by
  simp only [rows, mem_filter, mem_product, mem_range]
  omega

theorem interval_positions {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) :
    (positions h).filter (fun r => p.1 ≤ r ∧ r < p.2) = Ico p.1 p.2 := by
  obtain ⟨ha,hb,hc⟩ := mem_rows.mp hp
  ext r
  simp only [positions, mem_filter, mem_Ico]
  omega

theorem rowWeight_nonneg {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) (r : ℕ) :
    0 ≤ rowWeight h p r := by
  obtain ⟨ha,hb,hc⟩ := mem_rows.mp hp
  unfold rowWeight
  split_ifs with hr
  · rw [flow_inv_diff ha hb hc]
    exact mul_nonneg (gap_pos (by omega) (by omega)).le (inv_nonneg.mpr (node_diff_pos ha hb hc).le)
  · exact le_rfl

theorem rowWeight_sum {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) :
    ∑ r ∈ positions h, rowWeight h p r = 1 := by
  obtain ⟨ha,hb,hc⟩ := mem_rows.mp hp
  simp only [rowWeight, ← sum_filter, interval_positions hp, ← sum_mul, sum_gaps _ _ _ hb.le,
    flow_inv_diff ha hb hc, mul_inv_cancel₀ (node_diff_pos ha hb hc).ne']

theorem cut_as_sum {h r : ℕ} (hr : r<h) :
    cut h r = ∑ i ∈ range h, ∑ j ∈ range h,
      if i ≤ r ∧ r < j then flow h i j else 0 := by
  have hs : (range h).filter (· ≤ r) = range (r+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [cut, ← hs, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i≤r
  · simp [hi, sum_filter]
  · simp [hi]

theorem columnWeight_sum (n : ℕ) (hn : 0<n) {r : ℕ} (hr : r ∈ positions (2*n+1)) :
    ∑ p ∈ rows (2*n+1), rowWeight (2*n+1) p r = n := by
  let h := 2*n+1
  have hr' : 0<r ∧ r+1<h := by
    have hmem := mem_Ico.mp (show r ∈ Ico 1 ((2*n+1)-1) from hr)
    dsimp [h]
    omega
  rw [← weighted_cut n r hn hr'.1 hr'.2]
  change ∑ p ∈ rows h, rowWeight h p r = gap h r * cut h r
  rw [cut_as_sum (by omega), rows, sum_filter, sum_product, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hi : i=0
  · subst i
    simp [flow, angle]
  · by_cases hij : i<j
    · simp [show 0 < i by omega, hij, rowWeight, mul_ite]
    · have hz : ¬(i≤r ∧ r<j) := by omega
      simp [hij, hz]

theorem cloned_row_sum (n : ℕ) (hn : 0<n) {p : ℕ × ℕ} (hp : p ∈ rows (2*n+1)) :
    ∑ r ∈ positions (2*n+1), ∑ _k ∈ range n, rowWeight (2*n+1) p r / n = 1 := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sum_const, card_range, nsmul_eq_mul, mul_comm (n : ℝ), div_mul_cancel₀ _ hne]
  exact rowWeight_sum hp

theorem cloned_column_sum (n : ℕ) (hn : 0<n) {r : ℕ} (hr : r ∈ positions (2*n+1)) :
    ∑ p ∈ rows (2*n+1), rowWeight (2*n+1) p r / n = 1 := by
  rw [← sum_div, columnWeight_sum n hn hr, div_self (by exact_mod_cast hn.ne')]

end WronskianGrowth
