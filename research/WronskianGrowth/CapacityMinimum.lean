import IntervalScaling

/-! Weighted Jensen's inequality proves global optimality at the cotangent gaps. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def intervalSum (u : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := ∑ r ∈ Ico p.1 p.2, u r

def logRatio (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  (∑ p ∈ rows (2*n+1), log (intervalSum u p)) -
    n * ∑ r ∈ positions (2*n+1), log (u r)

theorem gap_pos_at {h r : ℕ} (hr : r ∈ positions h) : 0 < gap h r := by
  have := mem_Ico.mp (show r ∈ Ico 1 (h-1) from hr)
  exact gap_pos (by omega) (by omega)

theorem intervalSum_pos {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) (u : ℕ → ℝ)
    (hu : ∀ r ∈ positions h, 0 < u r) : 0 < intervalSum u p := by
  obtain ⟨hi,hij,hj⟩ := mem_rows.mp hp
  have hpos (r : ℕ) (hr : r ∈ Ico p.1 p.2) : 0 < u r := by
    apply hu
    have := mem_Ico.mp hr
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  exact sum_pos hpos ⟨p.1, mem_Ico.mpr ⟨le_rfl,hij⟩⟩

theorem intervalSum_ratio {h : ℕ} {p : ℕ × ℕ} (hp : p ∈ rows h) (u : ℕ → ℝ) :
    ∑ r ∈ positions h, rowWeight h p r * (u r / gap h r) =
      intervalSum u p / intervalSum (gap h) p := by
  obtain ⟨hi,hij,hj⟩ := mem_rows.mp hp
  have term (r : ℕ) (hr : r ∈ positions h) :
      rowWeight h p r * (u r / gap h r) =
      (if p.1 ≤ r ∧ r < p.2 then u r * flow h p.1 p.2 else 0) := by
    rw [rowWeight]
    split_ifs
    · field_simp [(gap_pos_at hr).ne']
    · simp
  rw [sum_congr rfl term, ← sum_filter, interval_positions hp, ← sum_mul, flow_inv_diff hi hij hj]
  simp only [intervalSum, sum_gaps _ _ _ hij.le, div_eq_mul_inv]

theorem minimizing_grid (n : ℕ) (hn : 0<n) (u : ℕ → ℝ)
    (hu : ∀ r ∈ positions (2*n+1), 0 < u r) :
    logRatio n (gap (2*n+1)) ≤ logRatio n u := by
  let h := 2*n+1
  have perRow (p : ℕ × ℕ) (hp : p ∈ rows h) :
      (∑ r ∈ positions h, rowWeight h p r * log (u r/gap h r)) ≤
        log (intervalSum u p) - log (intervalSum (gap h) p) := by
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun r (_ : r ∈ positions h) => rowWeight_nonneg hp r) (rowWeight_sum hp)
      (p := fun r => u r / gap h r)
      (fun r hr => show 0 < u r/gap h r from div_pos (hu r hr) (gap_pos_at hr))
    simpa only [smul_eq_mul, intervalSum_ratio hp, log_div (intervalSum_pos hp u hu).ne'
      (intervalSum_pos hp (gap h) (fun _ hr => gap_pos_at hr)).ne'] using hJ
  have htotal := sum_le_sum perRow
  rw [sum_comm, sum_sub_distrib] at htotal
  have perCol (r : ℕ) (hr : r ∈ positions h) :
      ∑ p ∈ rows h, rowWeight h p r * log (u r/gap h r) =
        n * (log (u r)-log (gap h r)) := by
    rw [← sum_mul, columnWeight_sum n hn hr, log_div (hu r hr).ne' (gap_pos_at hr).ne']
  rw [sum_congr rfl perCol, ← mul_sum, sum_sub_distrib, mul_sub] at htotal
  dsimp only [logRatio]
  dsimp only [h] at htotal
  linarith

end WronskianGrowth
