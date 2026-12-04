import KaprekarLevelBags
import KaprekarLevelGeometry

/-! Exact counts in the four windows selected by the endpoint conditions. -/
namespace KaprekarLevelWindows
open Finset KaprekarImageCodes KaprekarFiberFactors KaprekarFiberEndpoints KaprekarMomentTerms
open KaprekarMomentWindows KaprekarLevelGeometry KaprekarLevelBags KaprekarSlotCounts KaprekarMultiplicityKernels

def windowCount (b a d n : ℕ) (c : Term) (v : ℕ) :=
  if enabled b a d c then count (axes b a d c) (free b a d c) n v else 0

def selectedHit (b a d : ℕ) (c : Term) (p : Multiset ℕ) (v : ℕ) :=
  if enabled b a d c then
    (if selected a d c p then hit v (product p (max (a-1) d) (KaprekarFiberFactors.interior b)) else 0)
  else 0

theorem window_sum {b a d : ℕ} (pd : 1≤d) (lr : lower a d≤rank b) (c : Term) (n v : ℕ) :
    (∑ p∈choices (lower a d) (rank b-lower a d) n,selectedHit b a d c p v) = windowCount b a d n c v := by
  by_cases ok : enabled b a d c
  · simp only [selectedHit,windowCount,ok,if_true]
    rw [← Finset.sum_filter,selected_choices pd lr]
    let lo:=start a d c
    let q:=width b a d c
    let u:=active b a d
    change _=count (block lo q u).card (q-(block lo q u).card) n v
    rw [← bag_count]
    apply sum_congr rfl
    intro p hp
    apply congrArg (hit v)
    symm
    apply Finset.prod_subset Finset.inter_subset_right
    intro j hj outside
    have no : j∉p := by
      intro h
      exact outside (mem_inter.mpr ⟨mem_Ico.mpr (((mem_choices ..).mp hp).1 j h),hj⟩)
    simp [Multiset.count_eq_zero.mpr no]
  · simp [selectedHit,windowCount,ok]

def combine {R : Type*} [AddGroup R] (g : Term → ℕ → R) (v : ℕ) :=
  g broad v + (g low (v-1)-g low v) + (g high (v-1)-g high v) +
    (g both (v-2)-g both (v-1)-g both (v-1)+g both v)

theorem combine_sum {α R : Type*} [AddCommGroup R] (s : Finset α) (g : α → Term → ℕ → R) (v : ℕ) :
    (∑ x∈s,combine (g x) v)=combine (fun c t => ∑ x∈s,g x c t) v := by
  simp [combine,Finset.sum_add_distrib,Finset.sum_sub_distrib]

private theorem shifted (v p i : ℕ) (hp : 0<p) : hit v (p+i)=hit (v-i) p := by
  simp [hit,show p+i=v ↔ p=v-i by omega]

private theorem masks (b a d : ℕ) (c : Term) (p : Multiset ℕ) (v : ℕ) :
    selectedHit b a d c p v = (if c.low then lowExtra b a d p else 1) *
      (if c.high then highExtra b a d p else 1) *
      hit v (product p (max (a-1) d) (KaprekarFiberFactors.interior b)) := by
  rcases c with ⟨t,l,h⟩
  cases l <;> cases h <;> simp [selectedHit,lowExtra,highExtra,enabled,selected] <;>
    split_ifs <;> simp_all

theorem point (b a d : ℕ) (p : Multiset ℕ) (v : ℕ) :
    (hit v (product p (max (a-1) d) (KaprekarFiberFactors.interior b)+lowExtra b a d p+highExtra b a d p):ℤ) =
      combine (fun c t => (selectedHit b a d c p t:ℤ)) v := by
  let x:=product p (max (a-1) d) (KaprekarFiberFactors.interior b)
  let l:=lowExtra b a d p
  let h:=highExtra b a d p
  have px : 0<x := by dsimp [x,product]; positivity
  have le : l≤1 := by dsimp [l,lowExtra]; split <;> decide
  have he : h≤1 := by dsimp [h,highExtra]; split <;> decide
  have e := KaprekarMultiplicityRecurrence.endpoint_shifts (fun j => (hit v j:ℤ)) x l h le he
  rw [shifted v x 1 px,shifted v x 2 px] at e
  rw [combine]
  simp only [masks,broad,low,high,both,Bool.false_eq_true,if_false,if_true,one_mul,mul_one]
  change (hit v (x+l+h):ℤ)=_
  rw [e]
  dsimp only [x,l,h]
  push_cast
  ring

end KaprekarLevelWindows
