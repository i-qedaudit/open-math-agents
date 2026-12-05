import Mathlib

/-! Cancelling a binary cyclic difference on zero-augmentation coefficients. -/

namespace YoungOddGroup

variable {n : ℕ} [NeZero n]

def difference (f : ZMod n → ZMod 2) (i : ZMod n) : ZMod 2 :=
  f i + f (i + 1)

theorem sum_translate (f : ZMod n → ZMod 2) :
    (∑ i, f (i + 1)) = ∑ i, f i := by
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f

theorem sum_difference (f : ZMod n → ZMod 2) : ∑ i, difference f i = 0 := by
  simp only [difference, Finset.sum_add_distrib, sum_translate, CharTwo.add_self_eq_zero]

theorem constant_of_difference_zero (f : ZMod n → ZMod 2)
    (h : difference f = 0) (i : ZMod n) : f i = f 0 := by
  have hs (j : ZMod n) : f (j+1) = f j := by
    have hv := congrFun h j
    change f j + f (j+1) = 0 at hv
    rw [add_comm, add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hv
    exact hv
  have hn (k : ℕ) : f (k : ZMod n) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ, hs] using ih
  simpa only [ZMod.natCast_zmod_val] using hn i.val

theorem difference_injective_on_augmentation (hn : Odd n) (f : ZMod n → ZMod 2)
    (h : difference f = 0) (hs : ∑ i, f i = 0) : f = 0 := by
  have hc := constant_of_difference_zero f h
  have hz : (n : ZMod 2) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff n 2).not.mpr hn.not_two_dvd_nat
  have hsum : (∑ i, f i) = (n : ZMod 2) * f 0 := by
    calc
      _ = ∑ _i : ZMod n, f 0 := Finset.sum_congr rfl fun i _ => hc i
      _ = _ := by simp
  rw [hsum] at hs
  have h0 := (mul_eq_zero.mp hs).resolve_left hz
  funext i
  exact (hc i).trans h0

theorem cancel_three_differences (hn : Odd n) (f : ZMod n → ZMod 2)
    (h : difference (difference (difference f)) = 0) (hs : ∑ i, f i = 0) : f = 0 := by
  apply difference_injective_on_augmentation hn f _ hs
  apply difference_injective_on_augmentation hn (difference f) _ (sum_difference f)
  exact difference_injective_on_augmentation hn _ h (sum_difference (difference f))

/-- Mirrored pairs of terms have augmentation zero in characteristic two. -/
theorem mirror_augmentation {ι : Type*} [Fintype ι] (s : ZMod n) (r : ι → ZMod n) :
    (∑ x : ZMod n, ∑ i, ((if x = r i then 1 else 0 : ZMod 2) +
      (if x = s-r i then 1 else 0 : ZMod 2))) = 0 := by
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, CharTwo.add_self_eq_zero]

end YoungOddGroup
