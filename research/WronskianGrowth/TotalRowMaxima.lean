import RowConcentration

/-! A logarithmic bound on the sum of the maxima of all interval rows. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def reciprocal (k : ℕ) : ℝ := (k : ℝ)⁻¹

def reciprocalSum (h : ℕ) : ℝ := ∑ k ∈ range h, reciprocal (k+1)

theorem reciprocal_nonneg (k : ℕ) : 0 ≤ reciprocal k := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem reciprocalSum_log (h : ℕ) : reciprocalSum h ≤ 1 + log h := by
  simpa only [reciprocalSum, reciprocal, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log h

theorem reciprocal_start (h : ℕ) : (∑ k ∈ range h, reciprocal k) ≤ reciprocalSum h := by
  have h1 := sum_range_succ reciprocal h
  have h2 := sum_range_succ' reciprocal h
  rw [h1] at h2
  have hz : reciprocal 0 = 0 := by simp [reciprocal]
  rw [hz, add_zero] at h2
  unfold reciprocalSum
  linarith only [h2, reciprocal_nonneg h]

theorem reciprocal_reverse (h : ℕ) :
    (∑ i ∈ range h, reciprocal (h-i)) = reciprocalSum h := by
  unfold reciprocalSum
  rw [← sum_range_reflect (fun i => reciprocal (i+1)) h]
  apply sum_congr rfl
  intro i hi
  congr 1
  have := mem_range.mp hi
  omega

theorem reciprocal_lengths {h j : ℕ} (hj : j ≤ h) :
    (∑ i ∈ range h, reciprocal (j-i)) ≤ reciprocalSum h := by
  have hz : ∑ i ∈ Ico j h, reciprocal (j-i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := (mem_Ico.mp hi).1
    simp [Nat.sub_eq_zero_of_le this, reciprocal]
  rw [← sum_range_add_sum_Ico (fun i => reciprocal (j-i)) hj, hz, add_zero, reciprocal_reverse]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => reciprocal_nonneg _)

def rowMajorant (h : ℕ) (p : ℕ × ℕ) : ℝ :=
  π^2 * (reciprocal (p.2-p.1) + reciprocal p.1 + reciprocal (h-p.2))

theorem probability_le_majorant {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) (r : ℕ) :
    rowWeight h p r ≤ rowMajorant h p := by
  apply (row_probability_bound hp r).trans
  rw [rowMajorant, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg π)
  change reciprocal (shortLength h p.1 p.2) ≤ _
  simp only [shortLength, min_def]
  split_ifs <;> linarith only [reciprocal_nonneg (p.2-p.1), reciprocal_nonneg p.1,
    reciprocal_nonneg (h-p.2)]

theorem sum_majorants (h : ℕ) :
    ∑ p ∈ rows h, rowMajorant h p ≤ 3*π^2*h*(1+log h) := by
  have subset' : rows h ⊆ range h ×ˢ range h := filter_subset _ _
  have he := sum_le_sum_of_subset_of_nonneg subset' (f := rowMajorant h) (fun p _ _ => by
    unfold rowMajorant
    exact mul_nonneg (sq_nonneg π) (add_nonneg (add_nonneg (reciprocal_nonneg _) (reciprocal_nonneg _))
      (reciprocal_nonneg _)))
  rw [sum_product] at he
  have lengths : (∑ i ∈ range h, ∑ j ∈ range h, reciprocal (j-i)) ≤ h*reciprocalSum h := by
    rw [sum_comm]
    exact (sum_le_sum (fun j hj => reciprocal_lengths (mem_range.mp hj).le)).trans_eq (by simp)
  have starts : (∑ i ∈ range h, ∑ _j ∈ range h, reciprocal i) ≤ h*reciprocalSum h := by
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (reciprocal_start h) (Nat.cast_nonneg _)
  have ends : (∑ _i ∈ range h, ∑ j ∈ range h, reciprocal (h-j)) = h*reciprocalSum h := by
    rw [reciprocal_reverse]
    simp
  apply he.trans
  simp only [rowMajorant, ← mul_sum, sum_add_distrib]
  calc
    _ ≤ π^2 * (h*reciprocalSum h + h*reciprocalSum h + h*reciprocalSum h) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add lengths starts) ends.le) (sq_nonneg π)
    _ = 3*π^2*h*reciprocalSum h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocalSum_log h) (by positivity)

theorem positions_nonempty (n : ℕ) (hn : 0 < n) : (positions (2*n+1)).Nonempty :=
  ⟨1, mem_Ico.mpr ⟨le_rfl,by omega⟩⟩

def rowMaximum (n : ℕ) (hn : 0<n) (p : ℕ × ℕ) : ℝ :=
  (positions (2*n+1)).sup' (positions_nonempty n hn) (rowWeight (2*n+1) p)

theorem total_row_maxima (n : ℕ) (hn : 0<n) : ∑ p ∈ rows (2*n+1), rowMaximum n hn p ≤
    3*π^2*(2*n+1 : ℕ)*(1+log (2*n+1 : ℕ)) := by
  apply le_trans _ (sum_majorants (2*n+1))
  apply sum_le_sum
  intro p hp
  exact sup'_le _ _ (fun r _ => probability_le_majorant hp r)

end WronskianGrowth
