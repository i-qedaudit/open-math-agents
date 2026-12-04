import RectResidues

/-! Complete periods in a finite sum of residue weights. -/
namespace RectPeriods
open Finset RectResidues

theorem periodic_sum (k t tail : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range ((k+1)*t+tail), f (i%(k+1))) =
      t*(∑ i ∈ range (k+1), f i) + ∑ i ∈ range tail, f (i%(k+1)) := by
  have shift (j i : ℕ) : ((k+1)*j+i)%(k+1)=i%(k+1) := by simp [Nat.add_mod]
  have block : (∑ i ∈ range (k+1), f (i%(k+1)))=∑ i ∈ range (k+1), f i := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  have chunks (j : ℕ) : (∑ i ∈ range ((k+1)*j), f (i%(k+1)))=j*(∑ i ∈ range (k+1), f i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ (k+1) j,sum_range_add,ih,Nat.succ_mul j]
      simp only [shift,block]
  rw [sum_range_add,chunks]
  simp only [shift]

theorem residue_count {k b tail : ℕ} (hb : b<k+1) (ht : tail ≤ k+1) (t : ℕ) :
    ((range ((k+1)*t+tail)).filter fun i => i%(k+1)=b).card =
      t+(if b<tail then 1 else 0) := by
  let f (i : ℕ) := if i=b then 1 else 0
  have each (s : ℕ) : (∑ i ∈ range s, f i)=if b<s then 1 else 0 := by
    simp [f,mem_range]
  have rest : (∑ i ∈ range tail, f (i%(k+1)))=∑ i ∈ range tail, f i := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le ht)]
  have h := periodic_sum k t tail f
  rw [rest,each,each,if_pos hb,Nat.mul_one] at h
  simpa only [card_filter,f] using h

end RectPeriods
