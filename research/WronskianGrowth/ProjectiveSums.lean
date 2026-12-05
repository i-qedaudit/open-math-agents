import GridProduct
import IntervalScaling

/-! Cancellation of vertex factors between all chords and cyclic adjacent chords. -/

noncomputable section
namespace WronskianGrowth
open Finset Real

def pairSum (h : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range h, ∑ i ∈ range j, f i j

def cycleSum (h : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (h-1), f i (i+1)) + f 0 (h-1)

theorem pair_vertex_sum (h : ℕ) (v : ℕ → ℝ) :
    pairSum (h+1) (fun i j => v i + v j) = h * ∑ i ∈ range (h+1), v i := by
  induction h with
  | zero => simp [pairSum]
  | succ h ih =>
    change (∑ j ∈ range ((h+1)+1), ∑ i ∈ range j, (v i+v j)) = _
    rw [sum_range_succ, show (∑ j ∈ range (h+1), ∑ i ∈ range j, (v i+v j)) =
      pairSum (h+1) (fun i j => v i + v j) from rfl, ih, sum_add_distrib]
    rw [sum_range_succ (f := v) (h+1)]
    simp only [Nat.cast_add_one, sum_const, card_range, nsmul_eq_mul]
    ring

theorem cycle_vertex_sum (h : ℕ) (v : ℕ → ℝ) :
    cycleSum (h+1) (fun i j => v i + v j) = 2 * ∑ i ∈ range (h+1), v i := by
  rw [cycleSum, Nat.add_sub_cancel, sum_add_distrib]
  have h1 := sum_range_succ v h
  have h2 := sum_range_succ' v h
  linarith

theorem pair_sub (h : ℕ) (f g : ℕ → ℕ → ℝ) :
    pairSum h (fun i j => f i j - g i j) = pairSum h f - pairSum h g := by
  simp [pairSum, sum_sub_distrib]

theorem cycle_sub (h : ℕ) (f g : ℕ → ℕ → ℝ) :
    cycleSum h (fun i j => f i j - g i j) = cycleSum h f - cycleSum h g := by
  simp only [cycleSum, sum_sub_distrib]
  ring

theorem cancel_vertex_factors (n : ℕ) (f : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :
    pairSum (2*n+1) (fun i j => f i j - (v i + v j)) -
      n * cycleSum (2*n+1) (fun i j => f i j - (v i + v j)) =
    pairSum (2*n+1) f - n * cycleSum (2*n+1) f := by
  rw [pair_sub, cycle_sub, pair_vertex_sum, cycle_vertex_sum]
  push_cast
  ring

theorem pair_congr {h : ℕ} {f g : ℕ → ℕ → ℝ}
    (hf : ∀ i j, i < j → j < h → f i j = g i j) : pairSum h f = pairSum h g := by
  exact sum_congr rfl (fun j hj => sum_congr rfl (fun i hi => hf i j (mem_range.mp hi) (mem_range.mp hj)))

theorem cycle_congr {h : ℕ} (hh : 1 < h) {f g : ℕ → ℕ → ℝ}
    (hf : ∀ i j, i < j → j < h → f i j = g i j) : cycleSum h f = cycleSum h g := by
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    exact hf i (i+1) (by omega) (by omega)
  · exact hf 0 (h-1) (by omega) (by omega)

theorem pair_of_rows (h : ℕ) (f : ℕ → ℕ → ℝ) (h0 : ∀ j, f 0 j = 0) :
    (∑ p ∈ rows h, f p.1 p.2) = pairSum h f := by
  rw [rows, sum_filter, sum_product, sum_comm, pairSum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hs : (range h).filter (· < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← hs, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i=0
  · subst i
    simp [h0]
  · simp [show 0 < i by omega]

theorem cycle_of_gaps (h : ℕ) (f : ℕ → ℕ → ℝ) (h0 : ∀ j, f 0 j = 0) :
    (∑ i ∈ positions h, f i (i+1)) = cycleSum h f := by
  rw [cycleSum, h0, add_zero]
  have hs : positions h = (range (h-1)).filter (0 < ·) := by
    ext i
    simp only [positions, mem_Ico, mem_filter, mem_range]
    omega
  rw [hs, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i=0
  · subst i
    simp [h0]
  · simp [show 0 < i by omega]

end WronskianGrowth
