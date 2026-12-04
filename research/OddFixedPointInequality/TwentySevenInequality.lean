import OddFixedPrefix
import OddFixedUnitGap

/-! A regular base-27 fixed family with two lower multiplicities below the excess. -/
namespace TwentySevenInequality
open KaprekarDigits LiftCore LiftBags OddFixedPairs OddCutRows OddFixedFrame
open OddAdjacentLevels DyadicFixedCounts DyadicFixedNatural DyadicFixedClassification OddFixedConsequences
open TwentyOneFixedInequality OddFixedPrefix

def copies (c p q : ℕ) : ℕ → ℕ
  | 1 | 3 | 5 | 13 | 21 | 23 | 25 => 2*c
  | 2 | 12 | 14 | 24 => c+q-p
  | 4 | 22 => c-p
  | 6 | 10 | 16 | 20 => c+q
  | 7 | 19 => 2*c-p
  | 8 | 18 => c-q
  | 9 | 17 => 2*c-p-q
  | 11 | 15 => 2*c-q
  | 26 => c
  | _ => 0

def lower (c p q : ℕ) := bag (fill (fun j : ℤ => copies c p q j.toNat) (labels 1 12))
def core (c p q : ℕ) := halves 13 (lower c p q) (2*c) c
def number27 (s c p q : ℕ) := number 26 s (core c p q)

theorem small (c p q : ℕ) : ∀ j∈lower c p q, 1 ≤ j ∧ j < 13 := by
  intro j h
  have mem := labels_mem.mp (fill_mem.mp (show j∈fill _ (labels 1 12) from h)).1
  norm_num at mem
  exact mem

theorem lower_digit (c p q : ℕ) (j : ℤ) :
    (lower c p q).count j=if 1 ≤ j ∧ j < 13 then copies c p q j.toNat else 0 := by
  unfold lower
  rw [Multiset.coe_count,fill_count ((labels_order 1 12).imp ne_of_lt)]
  norm_num [labels_mem]

theorem core_digit (c p q j : ℕ) (hi : j ≤ 26) : (core c p q).count (j:ℤ)=copies c p q j := by
  interval_cases j <;> norm_num [core,halves,Multiset.count_add,Multiset.count_nsmul,reflected,
    lower_digit,Int.toNat,copies]

theorem cover {c p q : ℕ} (pq : p ≤ q) (bound : p+q ≤ c) : covered 13 c (lower c p q) := by
  intro i hi
  interval_cases i <;> norm_num [padded,lower_digit,Int.toNat,copies] <;> omega

set_option maxHeartbeats 1800000 in
theorem closed {c p q : ℕ} (pq : p ≤ q) (bound : p+q ≤ c) : advance 26 (core c p q)=core c p q := by
  apply (OddAdjacentFixed.core_iff (m:=13) (by decide) (small c p q) (cover pq bound)).mpr
  intro j lo hi
  change (core c p q).count (j:ℤ)=_
  rw [core_digit c p q j (by omega)]
  interval_cases j <;> norm_num [level,padded,lower_digit,Int.toNat,copies] <;> omega

theorem prepared {c p q : ℕ} (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) : ready 26 (core c p q) := by
  refine ⟨OddFixedUnitGap.bounded_halves (by decide) (small c p q) _,?_⟩
  apply OddFixedUnitGap.one (m:=13) (by decide) (small c p q) _ (by omega)
  apply Multiset.count_pos.mp
  norm_num [lower_digit,Int.toNat,copies]
  omega

theorem realize {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    KaprekarNatural.digits 27 (number27 s c p q)=digitsWord 26 s (core c p q) ∧
    hist 26 (number27 s c p q)=outer 26 s (core c p q) ∧ step 27 (number27 s c p q)=number27 s c p q :=
  OddFixedFrame.realize (by decide) hs (prepared hp pq bound) (closed pq bound)

theorem digit {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) (j : ℕ) (hi : j ≤ 26) :
    count 26 (number27 s c p q) j=(if j=0 then s else 0)+copies c p q j+(if j=26 then s else 0) := by
  unfold count
  rw [(realize hs hp pq bound).2.1]
  simp only [outer,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,core_digit c p q j hi]
  by_cases z : j=0
  · subst j; simp
  · by_cases t : j=26
    · subst j; simp
    · simp [z,t,show (j:ℤ)≠26 by omega]

theorem member {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    index 26 s c (number27 s c p q) ∧ step 27 (number27 s c p q)=number27 s c p q := by
  let n := number27 s c p q
  have h (j : ℕ) (hi : j ≤ 26) := digit hs hp pq bound j hi
  have z : count 26 n 0=s := by simpa [copies] using h 0 (by decide)
  have e : count 26 n 26=s+c := by simpa [copies,Nat.add_comm] using h 26 (by decide)
  refine ⟨⟨⟨?_,?_⟩,z,e⟩,(realize hs hp pq bound).2.2⟩
  · intro d lo hi
    let j := d.toNat
    have lim : j ≤ 26 := by dsimp [j]; omega
    have positive : 0 < count 26 n j := by
      change 0 < count 26 (number27 s c p q) j
      rw [h j lim]
      interval_cases j <;> norm_num [copies] <;> omega
    simpa only [count,j,Int.toNat_of_nonneg lo] using positive
  · change count 26 n 0 < count 26 n 26
    omega

theorem passing {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    inequality 26 (count 26 (number27 s c p q)) ↔ p < q ∧ p+q < c := by
  let n := number27 s c p q
  let k := count 26 n
  obtain ⟨idx,fix⟩ := member hs hp pq bound
  have ex : excess 26 n=c := by unfold excess; rw [idx.2.1,idx.2.2]; omega
  have h (j : ℕ) (lo : 0 < j) (hi : j < 13) : k j=copies c p q j := by
    simpa [lo.ne',show j≠26 by omega] using digit hs hp pq bound j (by omega)
  have strict (j : ℕ) (lo : 0 < j) (hi : j+1 < 13) : c < k j+k (j+1) := by
    have lim : j ≤ 11 := by omega
    rw [h j lo (by omega),h (j+1) (by omega) hi]
    interval_cases j <;> norm_num [copies] <;> omega
  have intervals := fixed_lower (m:=13) (by decide) idx.1 fix
  change inequality 26 k ↔ ∀ h i : ℕ, h < i → i < 13 → prefixMass k i≠prefixMass k h+excess 26 n at intervals
  rw [ex] at intervals
  change inequality 26 k ↔ _
  rw [intervals,strict_pairs strict]
  constructor
  · intro all
    have two := all 2 (by decide) (by decide)
    have nine := all 9 (by decide) (by decide)
    rw [h 2 (by decide) (by decide)] at two
    rw [h 9 (by decide) (by decide)] at nine
    change c+q-p≠c at two
    change 2*c-p-q≠c at nine
    omega
  · rintro ⟨lt,less⟩ j lo hi
    rw [h j lo hi]
    interval_cases j <;> simp [copies] <;> omega

theorem width {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    (Nat.digits 27 (number27 s c p q)).length=2*s+39*c+2*q-10*p := by
  have card : (lower c p q).card=18*c+q-5*p := by
    change (fill (fun j : ℤ => copies c p q j.toNat) (labels 1 12)).length=_
    norm_num [fill,labels,Int.toNat,copies]
    omega
  have size := congrArg Multiset.card (realize hs hp pq bound).2.1
  simp only [hist,KaprekarNatural.digits,Multiset.coe_card,List.length_map,outer,core,halves,
    Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,Multiset.card_map,Nat.mul_one] at size
  change (Nat.digits 27 (number27 s c p q)).length=s+((lower c p q).card+2*c+(lower c p q).card+c)+s at size
  rw [card] at size
  omega

end TwentySevenInequality
