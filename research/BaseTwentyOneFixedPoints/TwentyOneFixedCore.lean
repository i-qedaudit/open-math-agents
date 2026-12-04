import OddAdjacentFixed
import OddFixedUnitGap

/-! Realization of every regular base-21 histogram in the classification. -/
namespace TwentyOneFixedCore
open KaprekarDigits LiftCore LiftBags OddFixedPairs OddCutRows OddFixedFrame
open OddAdjacentLevels DyadicFixedCounts

def digitCopies (c e : ℕ) : ℕ → ℕ
  | 1 | 3 | 5 | 10 | 15 | 17 | 19 => 2*c
  | 2 | 6 | 7 | 9 | 11 | 13 | 14 | 18 => 2*c-(c-e)
  | 4 | 16 => e
  | 8 | 12 => e+(c-e)
  | 20 => c
  | _ => 0

def lower (c e : ℕ) := bag (fill (fun j : ℤ => digitCopies c e j.toNat) (labels 1 9))
def core (c e : ℕ) := halves 10 (lower c e) (2*c) c
def number21 (s c e : ℕ) := number 20 s (core c e)

theorem small (c e : ℕ) : ∀ j∈lower c e, 1 ≤ j ∧ j < 10 := by
  intro j h
  have mem := labels_mem.mp (fill_mem.mp (show j∈fill _ (labels 1 9) from h)).1
  norm_num at mem
  exact mem

theorem lower_digit (c e : ℕ) (j : ℤ) :
    (lower c e).count j=if 1 ≤ j ∧ j < 10 then digitCopies c e j.toNat else 0 := by
  unfold lower
  rw [Multiset.coe_count,fill_count ((labels_order 1 9).imp ne_of_lt)]
  norm_num [labels_mem]

theorem core_digit (c e j : ℕ) (hi : j ≤ 20) : (core c e).count (j:ℤ)=digitCopies c e j := by
  interval_cases j <;> norm_num [core,halves,Multiset.count_add,Multiset.count_nsmul,reflected,
    lower_digit,Int.toNat,digitCopies]

theorem core_positive {c e : ℕ} (hc : 0 < c) (he : 0 < e) {j : ℕ} (lo : 0 < j) (hi : j ≤ 20) :
    0 < (core c e).count (j:ℤ) := by
  rw [core_digit _ _ _ hi]
  interval_cases j <;> simp [digitCopies] <;> omega

theorem cover (c e : ℕ) : covered 10 c (lower c e) := by
  intro i hi
  interval_cases i <;> norm_num [padded,lower_digit,Int.toNat,digitCopies] <;> omega

set_option maxHeartbeats 1200000 in
theorem closed (c e : ℕ) : advance 20 (core c e)=core c e := by
  apply (OddAdjacentFixed.core_iff (m:=10) (by decide) (small c e) (cover c e)).mpr
  intro j lo hi
  change (core c e).count (j:ℤ)=_
  rw [core_digit c e j (by omega)]
  interval_cases j <;> norm_num [level,padded,lower_digit,Int.toNat,digitCopies] <;> omega

theorem prepared {c e : ℕ} (hc : 0 < c) : ready 20 (core c e) := by
  refine ⟨OddFixedUnitGap.bounded_halves (by decide) (small c e) _,?_⟩
  apply OddFixedUnitGap.one (m:=10) (by decide) (small c e) _ hc
  apply Multiset.count_pos.mp
  norm_num [lower_digit,Int.toNat,digitCopies]
  omega

theorem realize {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) :
    KaprekarNatural.digits 21 (number21 s c e)=digitsWord 20 s (core c e) ∧
    hist 20 (number21 s c e)=outer 20 s (core c e) ∧ step 21 (number21 s c e)=number21 s c e :=
  OddFixedFrame.realize (by decide) hs (prepared hc) (closed c e)

end TwentyOneFixedCore
