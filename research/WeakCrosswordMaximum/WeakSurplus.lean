import WeakGrid

/-! Bookkeeping for three distinguished separator coordinates. -/
namespace WeakSurplus
open Finset WeakLines WeakGrid

def picked : Finset ℕ := {3,7,11}

theorem picked_card : picked.card = 3 := by decide

theorem picked_special {m : ℕ} (hm : 4 ≤ m) : picked ⊆ special m := by
  intro i hi
  simp only [picked,mem_insert,mem_singleton] at hi
  have dim : size m = 4*m-1 := rfl
  rcases hi with rfl|rfl|rfl <;> apply mem_special.mpr <;> constructor <;> omega

def base (m : ℕ) (g : Board) (f i : ℕ) : ℕ :=
  (if i ∈ maxima m g then 0 else 1) + (if i ∈ picked then f else 0)

def extraAt (m : ℕ) (g : Board) (f i : ℕ) : ℕ := deficit m (g i) - base m g f i

def extraTotal (m : ℕ) (g : Board) (f : ℕ) : ℕ :=
  ∑ i ∈ range (size m), extraAt m g f i

def Fits (m : ℕ) (g : Board) (f : ℕ) : Prop :=
  ∀ i < size m, base m g f i ≤ deficit m (g i)

theorem fits_zero {m : ℕ} {g : Board} (h : Legal (size m) g) : Fits m g 0 := by
  intro i hi
  by_cases mx : i ∈ maxima m g
  · simp [base,mx]
  · simpa [base,mx] using positive_deficit h hi mx

theorem fits_from_special {m f : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g)
    (need : ∀ i ∈ special m, 1+f ≤ deficit m (g i)) : Fits m g f := by
  intro i hi
  by_cases chosen : i ∈ picked
  · have bound := need i (picked_special hm chosen)
    by_cases mx : i ∈ maxima m g <;> simp [base,mx,chosen] <;> omega
  · have bound := fits_zero h i hi
    simpa [base,chosen] using bound

theorem balance {m f : ℕ} {g : Board} (hm : 4 ≤ m) (fits : Fits m g f) :
    cost m g + (maxima m g).card = size m + 3*f + extraTotal m g f := by
  let all := range (size m)
  have maxSub : maxima m g ⊆ all := filter_subset ..
  have pickSub : picked ⊆ all := fun i hi => mem_range.mpr (mem_special.mp (picked_special hm hi)).1
  have point (i : ℕ) (hi : i ∈ all) :
      deficit m (g i) + (if i ∈ maxima m g then 1 else 0) =
      1 + ((if i ∈ picked then f else 0) + extraAt m g f i) := by
    have b := fits i (mem_range.mp hi)
    unfold extraAt base at *
    split_ifs at * <;> omega
  have maxsum : (∑ i ∈ all, if i ∈ maxima m g then 1 else 0) = (maxima m g).card := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter,inter_eq_right.mpr maxSub]
  have picksum : (∑ i ∈ all, if i ∈ picked then f else 0) = 3*f := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter,inter_eq_right.mpr pickSub,picked_card]
  have eq := sum_congr rfl point
  simp only [sum_add_distrib,maxsum,picksum,sum_const,all,card_range,nsmul_eq_mul,Nat.mul_one] at eq
  simpa [cost,extraTotal,Nat.add_assoc] using eq

theorem ordinary_base {m f i : ℕ} {g : Board} (hm : 4 ≤ m)
    (ord : i ∈ ordinary m) (notMax : i ∉ maxima m g) : base m g f i = 1 := by
  have np : i ∉ picked := fun hi => (mem_ordinary.mp ord).2 (mem_special.mp (picked_special hm hi)).2
  simp [base,notMax,np]

theorem two_extras {m f a b : ℕ} {g : Board} (ha : a < size m) (hb : b < size m)
    (lt : a < b) (ea : 1 ≤ extraAt m g f a) (eb : 1 ≤ extraAt m g f b) :
    2 ≤ extraTotal m g f := by
  have sub : ({a,b} : Finset ℕ) ⊆ range (size m) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact mem_range.mpr (by omega)
  have h := sum_le_sum_of_subset (f:=extraAt m g f) sub
  simp only [sum_insert (show a ∉ ({b}:Finset ℕ) by simpa using lt.ne),sum_singleton] at h
  unfold extraTotal
  omega

end WeakSurplus
