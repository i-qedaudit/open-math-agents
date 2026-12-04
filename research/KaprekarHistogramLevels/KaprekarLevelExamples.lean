import KaprekarLevelFormula

/-! The small bases and a full decimal distribution. -/
namespace KaprekarLevelExamples
open Finset KaprekarLevelFormula KaprekarLevelWindows KaprekarLevelBags KaprekarLevelGeometry
open KaprekarFiberSpectrum KaprekarMomentImages KaprekarMultiplicityKernels KaprekarMultiplicityRecurrence

private theorem short (b : ℕ) (v : ℕ) : formula b 0 v=(hit v 1:ℤ) := by simp [formula]

private theorem binary_long (n v : ℕ) : formula 2 (n+2) v=if v=1 then (n:ℤ)+3 else 0 := by
  have broad2 (t : ℕ) : windowCount 2 1 1 n broad t=if t=1 then n+1 else 0 := by
    change count 0 1 n t=_
    rw [no_factors,Nat.choose_one_right]
  have one : singleSum 2 (hit v)=hit v 1 := by
    change (∑ j∈range 1, hit v (KaprekarFiberSizes.singles 2 j).card)=_
    rw [Finset.sum_range_one]; rfl
  rw [formula]
  simp only [show 1≤n+2 by omega,show 2≤n+2 by omega,if_true,Nat.add_sub_cancel,
    show KaprekarImageCodes.half 2=1 by decide,Finset.Icc_self,Finset.sum_singleton,one,family,combine,broad2]
  change (hit v 1:ℤ)+hit v 1+((↑(if v=1 then n+1 else 0):ℤ)+(0-0)+(0-0)+(0-0-0+0))=_
  by_cases e : v=1
  · simp [hit,e]; omega
  · simp [hit,e,eq_comm]

theorem binary (m v : ℕ) : formula 2 m v=if v=1 then (m:ℤ)+1 else 0 := by
  cases m with
  | zero => rw [short]; by_cases e : v=1 <;> simp [hit,e,eq_comm]
  | succ m =>
    cases m with
    | zero =>
      change (hit v 1:ℤ)+↑(hit v 1)+0=_
      by_cases e : v=1 <;> simp [hit,e,eq_comm]
    | succ n => rw [binary_long]; push_cast; ring_nf

private theorem ternary_long (n v : ℕ) : formula 3 (n+2) v=
    if v=1 then 3+(n.choose 2:ℤ) else if v=2 then 2*(n:ℤ) else if v=3 then 1 else 0 := by
  have b (t : ℕ) : windowCount 3 1 1 n broad t=if t=1 then (n+2).choose 2 else 0 := by
    change count 0 2 n t=_; rw [no_factors]
  have l (t : ℕ) : windowCount 3 1 1 n low t=if t=1 then n+1 else 0 := by
    change count 0 1 n t=_; rw [no_factors,Nat.choose_one_right]
  have h (t : ℕ) : windowCount 3 1 1 n high t=if t=1 then n+1 else 0 := by
    change count 0 1 n t=_; rw [no_factors,Nat.choose_one_right]
  have u (t : ℕ) : windowCount 3 1 1 n both t=if t=1 then 1 else 0 := by
    change count 0 0 n t=_; rw [no_factors]; simp
  have one : singleSum 3 (hit v)=hit v 1+hit v 1 := by
    change (∑ j∈range 2, hit v (KaprekarFiberSizes.singles 3 j).card)=_
    rw [Finset.sum_range_succ,Finset.sum_range_one]; rfl
  have choose : (n+2).choose 2=n.choose 2+2*n+1 := by
    rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_succ_succ n 1]
    simp; omega
  rw [formula]
  simp only [show 1≤n+2 by omega,show 2≤n+2 by omega,if_true,Nat.add_sub_cancel,
    show KaprekarImageCodes.half 3=1 by decide,Finset.Icc_self,Finset.sum_singleton,one,family,combine,b,l,h,u,choose]
  simp only [hit,show 1=v ↔ v=1 by omega,show v-1=1 ↔ v=2 by omega,show v-2=1 ↔ v=3 by omega]
  split_ifs <;> push_cast <;> omega

theorem ternary (m v : ℕ) : formula 3 m v=
    if m=0 then (if v=1 then 1 else 0) else if m=1 then (if v=1 then 3 else 0)
    else if v=1 then 3+((m-2).choose 2:ℤ) else if v=2 then 2*((m-2:ℕ):ℤ) else if v=3 then 1 else 0 := by
  cases m with
  | zero => rw [short]; by_cases e : v=1 <;> simp [hit,e,eq_comm]
  | succ m =>
    cases m with
    | zero =>
      change (hit v 1:ℤ)+↑(hit v 1+hit v 1)+0=_
      by_cases e : v=1 <;> simp [hit,e,eq_comm]
    | succ n => simpa using ternary_long n v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem decimal_table (pad : Bool) {w : ℕ} (hw : w/2=4) :
    [1,2,3,4,5].map (fun v => ((level 10 pad w v).ncard:ℤ))=[77,146,52,40,6] := by
  simp_rw [exact_level (by decide : 2≤10),hw]
  decide +kernel

theorem decimal_tail (pad : Bool) {w v : ℕ} (hw : w/2=4) (hv : 5<v) : (level 10 pad w v).ncard=0 := by
  have eq : (level 10 pad w v).ncard=(level 10 false 8 v).ncard :=
    equal_spectrum (by decide) pad false hw v
  rw [eq,← ordinary_level (by decide : 2≤10)]
  have empty : {y∈KaprekarImageWords.integerImage 10 8 | (KaprekarFiberIntegers.integerFiber 10 8 y).ncard=v}=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,sz⟩
    have bound : (KaprekarFiberIntegers.integerFiber 10 8 y).ncard≤5 := KaprekarFiberLarge.decimal_eight.2 ⟨y,hy,rfl⟩
    exact (not_lt_of_ge (sz ▸ bound)) hv
  simp [empty]

end KaprekarLevelExamples
