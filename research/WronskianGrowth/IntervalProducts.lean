import IntervalScaling
import NaturalCoefficient

/-! Identify the indexed product over intervals with the operator coefficient polynomial. -/

noncomputable section
namespace WronskianGrowth
open Finset

variable {R : Type*} [CommSemiring R]

def segment (u : ℕ → R) : ℕ → ℕ → List R
  | _, 0 => []
  | a, k+1 => u a :: segment u (a+1) k

omit [CommSemiring R] in
theorem segment_ofFn (u : ℕ → R) (a k : ℕ) :
    segment u a k = List.ofFn (fun j : Fin k => u (a+j.val)) := by
  induction k generalizing a with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment, List.ofFn_succ, ih]
    simp only [Fin.val_zero, add_zero, List.cons.injEq, true_and]
    congr 1
    funext j
    congr 1
    simp only [Fin.val_succ]
    omega

theorem prefix_segment (u : ℕ → R) (i a k : ℕ) (hia : i≤a) :
    Wronskian.prefixProduct (∑ r ∈ Ico i a, u r) (segment u a k) =
      ∏ j ∈ Ico (a+1) (a+k+1), ∑ r ∈ Ico i j, u r := by
  induction k generalizing a with
  | zero => simp [segment, Wronskian.prefixProduct]
  | succ k ih =>
    rw [segment, Wronskian.prefixProduct, ← sum_Ico_succ_top hia, ih (a+1) (by omega)]
    rw [prod_eq_prod_Ico_succ_bot (show a+1<a+(k+1)+1 by omega)]
    rw [show a+1+k+1=a+(k+1)+1 by omega]

theorem interval_segment (u : ℕ → R) (a k : ℕ) :
    Wronskian.intervalProduct (segment u a k) =
      ∏ i ∈ Ico a (a+k+1), ∏ j ∈ Ico (i+1) (a+k+1), ∑ r ∈ Ico i j, u r := by
  induction k generalizing a with
  | zero => simp [segment, Wronskian.intervalProduct]
  | succ k ih =>
    change Wronskian.prefixProduct 0 (segment u a (k+1)) *
      Wronskian.intervalProduct (segment u (a+1) k) = _
    have hp := prefix_segment u a a (k+1) le_rfl
    simp only [Ico_self, sum_empty] at hp
    rw [hp, ih, prod_eq_prod_Ico_succ_bot (show a<a+(k+1)+1 by omega)]
    rw [show a+1+k+1=a+(k+1)+1 by omega]

theorem product_intervals (h : ℕ) (f : ℕ → ℕ → R) :
    (∏ p ∈ rows h, f p.1 p.2) = ∏ i ∈ Ico 1 h, ∏ j ∈ Ico (i+1) h, f i j := by
  have ha : Ico 1 h = (range h).filter (0 < ·) := by
    ext i
    simp only [mem_Ico, mem_filter, mem_range]
    omega
  rw [rows, prod_filter, prod_product, ha, prod_filter]
  apply prod_congr rfl
  intro i _
  have hb : Ico (i+1) h = (range h).filter (i < ·) := by
    ext j
    simp only [mem_Ico, mem_filter, mem_range]
    omega
  by_cases hi : 0 < i
  · simp [hi, hb, prod_filter]
  · simp [hi]

theorem interval_product_rows (n : ℕ) (hn : 0<n) (u : ℕ → R) :
    Wronskian.intervalProduct (segment u 1 (2*n-1)) =
      ∏ p ∈ rows (2*n+1), ∑ r ∈ Ico p.1 p.2, u r := by
  rw [interval_segment, product_intervals (2*n+1) (fun i j => ∑ r ∈ Ico i j, u r), show 1+(2*n-1)+1 = 2*n+1 by omega]

theorem fin_sum_positions (n : ℕ) (f : ℕ → R) :
    (∑ j : Fin (2*n-1), f (j.val+1)) = ∑ r ∈ positions (2*n+1), f r := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1)), positions, sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

theorem fin_prod_positions (n : ℕ) (f : ℕ → R) :
    (∏ j : Fin (2*n-1), f (j.val+1)) = ∏ r ∈ positions (2*n+1), f r := by
  rw [Fin.prod_univ_eq_prod_range (fun j => f (j+1)), positions, prod_Ico_eq_prod_range]
  simp [Nat.add_comm 1]

end WronskianGrowth
