import RectGrid

/-! Each nonmaximal line has a unit deficit. The first k separator lines can pay more. -/
namespace RectSurplus
open Finset RectResidues RectLines RectGrid
open WeakGrid (Board)

def base (k r c : ℕ) (g : Board) (f i : ℕ) : ℕ :=
  (if i ∈ maxima k r c g then 0 else 1)+(if i ∈ separators k k then f else 0)

def extraAt (k r c : ℕ) (g : Board) (f i : ℕ) : ℕ := loss k c (g i)-base k r c g f i

def extraTotal (k r c : ℕ) (g : Board) (f : ℕ) : ℕ :=
  ∑ i ∈ range (span k r), extraAt k r c g f i

def Fits (k r c : ℕ) (g : Board) (f : ℕ) : Prop :=
  ∀ i < span k r, base k r c g f i ≤ loss k c (g i)

theorem fits_zero {k r c : ℕ} {g : Board} (h : Legal k (span k r) (span k c) g) : Fits k r c g 0 := by
  intro i hi
  by_cases mx : i ∈ maxima k r c g
  · simp [base,mx]
  · simpa [base,mx] using loss_pos h hi mx

theorem fits_separators {k r c f : ℕ} {g : Board} (kr : k ≤ r) (h : Legal k (span k r) (span k c) g)
    (need : ∀ i ∈ separators k r, 1+f ≤ loss k c (g i)) : Fits k r c g f := by
  intro i hi
  by_cases chosen : i ∈ separators k k
  · have bound := need i (separator_subset kr chosen)
    by_cases mx : i ∈ maxima k r c g <;> simp [base,mx,chosen] <;> omega
  · have bound := fits_zero h i hi
    simpa [base,chosen] using bound

theorem balance {k r c f : ℕ} {g : Board} (kr : k ≤ r) (fits : Fits k r c g f) :
    cost k r c g + (maxima k r c g).card = span k r + k*f + extraTotal k r c g f := by
  let all := range (span k r)
  have maxSub : maxima k r c g ⊆ all := filter_subset ..
  have pickSub : separators k k ⊆ all := fun _ hi => mem_range.mpr (mem_separators.mp (separator_subset kr hi)).1
  have point (i : ℕ) (hi : i ∈ all) :
      loss k c (g i)+(if i ∈ maxima k r c g then 1 else 0)=
      1+((if i ∈ separators k k then f else 0)+extraAt k r c g f i) := by
    have b := fits i (mem_range.mp hi)
    unfold extraAt base at *
    split_ifs at * <;> omega
  have maxsum : (∑ i ∈ all, if i ∈ maxima k r c g then 1 else 0)=(maxima k r c g).card := by
    rw [←sum_filter]
    simp [filter_mem_eq_inter,inter_eq_right.mpr maxSub]
  have picksum : (∑ i ∈ all, if i ∈ separators k k then f else 0)=k*f := by
    rw [←sum_filter]
    simp [filter_mem_eq_inter,inter_eq_right.mpr pickSub,separator_card]
  have eq := sum_congr rfl point
  simp only [sum_add_distrib,maxsum,picksum,sum_const,all,card_range,nsmul_eq_mul,Nat.mul_one] at eq
  simpa [cost,extraTotal,Nat.add_assoc] using eq

theorem ordinary_base {k r c f i : ℕ} {g : Board} (kr : k ≤ r) (ord : i ∈ ordinary k r)
    (notMax : i ∉ maxima k r c g) : base k r c g f i=1 := by
  have np : i ∉ separators k k := fun hi =>
    (mem_ordinary.mp ord).2 (mem_separators.mp (separator_subset kr hi)).2
  simp [base,notMax,np]

theorem add_extras {k r c f v : ℕ} {g : Board} {J : Finset ℕ} (inside : J ⊆ range (span k r))
    (charge : ∀ i ∈ J, v ≤ extraAt k r c g f i) : J.card*v ≤ extraTotal k r c g f := by
  have p := sum_le_sum charge
  have e := sum_le_sum_of_subset (f:=extraAt k r c g f) inside
  simpa [extraTotal] using p.trans e

end RectSurplus
