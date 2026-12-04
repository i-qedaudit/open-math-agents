import KaprekarStabilityEvaluation

/-! The large multiplicities in base four have a truncated linear frequency. -/
namespace KaprekarStabilityFour
open Finset Polynomial KaprekarImageCodes KaprekarMomentImages KaprekarLevelFormula KaprekarLevelBags
open KaprekarLevelWindows KaprekarMultiplicityKernels KaprekarMultiplicityRecurrence
open KaprekarBoundaryWidth KaprekarStabilityEvaluation

private theorem one_slot {j : ℕ} (hj : 1≤j) (f n : ℕ) :
    count 1 f n j=if j-1≤n then (n-(j-1)+f).choose f else 0 := by
  have single : tuples 1 j={[j]} := by
    ext xs
    rw [mem_tuples,mem_singleton]
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp_all; omega
      | cons y ys => simp
  simp [count,single,excess]

private theorem single_four (v : ℕ) : singleSum 4 (hit v)=hit v 1+hit v 2 := by
  change (∑ j∈range 2,hit v (KaprekarFiberSizes.singles 4 j).card)=_
  rw [Finset.sum_range_succ,Finset.sum_range_one]; rfl

private theorem four_families (n : ℕ) {v : ℕ} (hv : 4≤v) :
    (∑ a∈Icc 1 (half 4),∑ d∈Icc 1 (half 4),family 4 a d n v)=
      (count 1 0 n (v-1):ℤ)+count 1 1 n v := by
  let k (a f t : ℕ) := (count a f n t:ℤ)
  have z (f : ℕ) {t : ℕ} (ne : t≠1) : k 0 f t=0 := by simp [k,no_factors,ne]
  have zv : v≠1 := by omega
  have p1 : v-1≠1 := by omega
  have p2 : v-2≠1 := by omega
  rw [show Icc 1 (half 4)=({1,2}:Finset ℕ) by decide]
  simp only [Finset.sum_insert (by decide : (1:ℕ)∉({2}:Finset ℕ)),Finset.sum_singleton]
  change ((k 1 1 v+(k 1 0 (v-1)-k 1 0 v)+(k 0 1 (v-1)-k 0 1 v)+
      (k 0 0 (v-2)-k 0 0 (v-1)-k 0 0 (v-1)+k 0 0 v))+
      (k 0 2 v+(0-0)+(0-0)+(0-0-0+0)))+
      ((k 1 0 v+(0-0)+(0-0)+(0-0-0+0))+(k 0 1 v+(0-0)+(0-0)+(0-0-0+0)))=k 1 0 (v-1)+k 1 1 v
  rw [z _ p1,z _ zv,z _ p2,z _ p1,z _ zv,z _ zv]
  abel

theorem exact_four {v : ℕ} (hv : 4≤v) (m : ℕ) : formula 4 m v=((m+1-v:ℕ):ℤ) := by
  have hv1 : 1≠v := by omega
  have hv2 : 2≠v := by omega
  rw [formula,single_four]
  simp only [hit,if_neg hv1,if_neg hv2,add_zero,Nat.cast_zero,ite_self,zero_add]
  by_cases width : 2≤ m
  · rw [if_pos width,four_families _ hv,one_slot (by omega : 1≤v-1),one_slot (by omega : 1≤v)]
    simp only [Nat.add_zero,Nat.choose_zero_right,Nat.choose_one_right]
    split_ifs <;> push_cast <;> omega
  · rw [if_neg width,show m+1-v=0 by omega,Nat.cast_zero]

theorem poly_four {v : ℕ} (hv : 4≤v) (m : ℕ) : atWidth 4 v m=(m:ℚ)+1-v := by
  let q:ℚ[X]:=X+1-C (v:ℚ)
  have eq (k : ℕ) (hk : v≤k) : q.eval (k:ℚ)=(formula 4 k v:ℚ) := by
    rw [exact_four hv]
    simp [q,Nat.cast_sub (by omega : v≤k+1)]
  simpa [q] using extrapolate (by omega : 1≤v) q eq m

theorem large_threshold {v t : ℕ} (hv : 4≤v) : agreesFrom 4 v t ↔ v-1≤t := by
  constructor
  · intro h
    by_contra! early
    have e := h (v-2) (by omega)
    rw [poly_four hv,exact_four hv,show v-2+1-v=0 by omega] at e
    push_cast [Nat.cast_sub (by omega : 2≤v)] at e
    linarith
  · intro fit m hm
    rw [poly_four hv,exact_four hv]
    push_cast [Nat.cast_sub (by omega : v≤ m+1)]
    rfl

end KaprekarStabilityFour
