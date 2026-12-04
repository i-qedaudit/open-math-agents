import KaprekarImageCounts

/-! Regroup endpoint pairs by the least allowed bin. -/
namespace KaprekarImageFormula
open KaprekarImageWords KaprekarImageCodes KaprekarImageCounts

private def grid (s : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, f (min i (j+1))

private theorem grid_succ (s : ℕ) (f : ℕ → ℕ) :
    grid (s+1) f=(s+1)*f 0+s*f 1+grid s (fun t => f (t+1)) := by
  have row (i : ℕ) : (∑ j ∈ Finset.range (s+1), f (min (i+1) (j+1))) =
      (∑ j ∈ Finset.range s, f (min i (j+1)+1))+f 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add,show min (i+1) 1=1 by omega]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1; omega
  rw [grid, Finset.sum_range_succ']
  simp_rw [row]
  simp [grid,Finset.sum_add_distrib]
  ac_rfl

private theorem grid_formula (s : ℕ) (f : ℕ → ℕ) :
    grid s f=s*f 0+∑ j ∈ Finset.range s, 2*(s-(j+1))*f (j+1) := by
  induction s generalizing f with
  | zero => simp [grid]
  | succ s ih =>
    rw [grid_succ, ih (fun t => f (t+1)),Finset.sum_range_succ' (fun j => 2*(s+1-(j+1))*f (j+1))]
    simp only [zero_add,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    ring

private theorem shift (s : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 s, f j = ∑ i ∈ Finset.range s, f (i+1) := by
  change ∑ j ∈ Finset.Ico 1 (s+1), f j = _
  rw [Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm 1]

theorem group_endpoints (s : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ Finset.Icc 1 s, ∑ d ∈ Finset.Icc 1 s, f (lower a d)) =
      s*f 0+∑ j ∈ Finset.range s, 2*(s-(j+1))*f (j+1) := by
  rw [← grid_formula,grid,shift]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift]
  simp [lower]

def formula (b m : ℕ) :=
  let s := half b
  let r := rank b
  let f := fun l => (m-2+(r-l)).choose (r-l)
  1 + (if 1 ≤ m then r else 0) +
    if 2 ≤ m then s*f 0+∑ j ∈ Finset.range s, 2*(s-(j+1))*f (j+1) else 0

theorem total_formula (b m : ℕ) : total b m=formula b m := by
  unfold total formula
  rw [group_endpoints (half b) (fun l => (m-2+(rank b-l)).choose (rank b-l))]

theorem exhaustive_formula {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    (wordImage b pad w).ncard=formula b (w/2) :=
  (count_words hb pad w).trans (total_formula ..)

theorem integer_formula {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (integerImage b w).ncard=formula b (w/2) :=
  (count_integers hb w).trans (total_formula ..)

end KaprekarImageFormula
