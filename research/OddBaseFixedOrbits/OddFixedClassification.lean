import OddFixedFrame
import OddFixedOrbits
import OddFixedNatural

/-! Classification of regular odd-base fixed integers when every interior multiplicity is at least the excess. -/
namespace OddFixedClassification
open KaprekarDigits LiftCore LiftBags LiftFamily FixedTransport FixedSubgroup
open OddFixedFrame OddFixedDecompose OddFixedOrbits

def profile (a t c : ℕ) (q : Bag) := c • full (a*t)+(outside a t c+q)
def integer (a t s c : ℕ) (q : Bag) := number (a*t) s (profile a t c q)

theorem core_data {v t c : ℕ} (ht : 0<t) (odd : Odd t) (hc : 0<c) {q : Bag} (ok : allowed (2^(v+1)) t q) :
    let a := 2^(v+1)
    let B := a*t
    ready B (profile a t c q) ∧ advance B (profile a t c q)=profile a t c q := by
  let a := 2^(v+1)
  let B := a*t
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 2 ≤ B := (LiftDyadic.power_ge v).trans (Nat.le_mul_of_pos_right _ ht)
  have ev : B%2=0 := by simp [B,a,pow_succ,Nat.mul_mod]
  have loc := located (c:=c) ha ht ok
  have symm : symmetric B (outside a t c+q) := by
    simp only [symmetric,Multiset.map_add,show (outside a t c).map (negDigit B)=_ from outside_sym ha ht odd c,
      show q.map (negDigit B)=_ from ok.2.1]
  exact ⟨(OddFixedBands.transition hb ev hc loc symm).1,(core_iff ht odd hc loc).mpr ⟨q,ok,rfl⟩⟩

theorem realize_parameter {v t s c : ℕ} (ht : 0<t) (odd : Odd t) (hs : 0<s) (hc : 0<c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) :
    let a := 2^(v+1)
    let B := a*t
    let n := integer a t s c q
    hist B n=outer B s (profile a t c q) ∧ countsAtLeast B s c n ∧ step (B+1) n=n := by
  let a := 2^(v+1)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨safe,fx⟩ := core_data (c:=c) ht odd hc ok
  obtain ⟨_,histEq,fixedNumber⟩ := realize (Nat.mul_pos ha ht) hs safe fx
  exact ⟨histEq,counts_of_frame (Nat.mul_pos ha ht) (located ha ht ok) histEq,fixedNumber⟩

theorem parameter_injective {v t s c : ℕ} (ht : 0<t) (odd : Odd t) (hs : 0<s) (hc : 0<c)
    {q r : Bag} (hq : allowed (2^(v+1)) t q) (hr : allowed (2^(v+1)) t r)
    (same : integer (2^(v+1)) t s c q=integer (2^(v+1)) t s c r) : q=r := by
  have left := (realize_parameter ht odd hs hc hq).1
  have right := (realize_parameter ht odd hs hc hr).1
  rw [same] at left
  have eq := left.symm.trans right
  simp only [outer,profile,add_left_cancel_iff,add_right_cancel_iff] at eq
  exact eq

theorem classification {v t s c : ℕ} (ht : 0<t) (odd : Odd t) (hs : 0<s) (hc : 0<c) (n : ℕ) :
    let a := 2^(v+1)
    let B := a*t
    (countsAtLeast B s c n ∧ step (B+1) n=n) ↔
      ∃! q : Bag, allowed a t q ∧ n=integer a t s c q := by
  let a := 2^(v+1)
  let B := a*t
  have hb : 2 ≤ B := (LiftDyadic.power_ge v).trans (Nat.le_mul_of_pos_right _ ht)
  change _ ↔ ∃! q : Bag, allowed a t q ∧ n=integer a t s c q
  constructor
  · rintro ⟨data,point⟩
    obtain ⟨e,loc,hh⟩ := extract (by omega : 0<B) data
    obtain ⟨_,coreFix,num⟩ := NineFixedCore.necessary (B:=B) hb hs (bounded_core loc) hh point
    obtain ⟨q,ok,form⟩ := (core_iff ht odd hc loc).mp coreFix
    have inum : n=integer a t s c q := by
      apply digits_inj (B:=B)
      change KaprekarNatural.digits (B+1) n=digitsWord B s (c • full B+e) at num
      rw [form] at num
      obtain ⟨safe,fx⟩ := core_data ht odd hc ok
      exact num.trans (realize (B:=B) (by omega) hs safe fx).1.symm
    refine ⟨q,⟨ok,inum⟩,?_⟩
    intro r h
    exact parameter_injective ht odd hs hc h.1 ok (h.2.symm.trans inum)
  · rintro ⟨q,⟨ok,rfl⟩,_⟩
    exact (realize_parameter ht odd hs hc ok).2

theorem orbit_classification {v t s c : ℕ} (ht : 0<t) (odd : Odd t) (hs : 0<s) (hc : 0<c) (n : ℕ) :
    let a := 2^(v+1)
    let B := a*t
    (countsAtLeast B s c n ∧ step (B+1) n=n) ↔
      ∃ k : ℤ → ℕ, constantOnOrbits a t k ∧ n=integer a t s c (weighted a t k) := by
  let a := 2^(v+1)
  have ha : 0<a := by dsimp [a]; positivity
  constructor
  · intro data
    obtain ⟨q,⟨ok,eq⟩,_⟩ := (classification ht odd hs hc n).mp data
    let k : ℤ → ℕ := fun j => q.count j
    have rep : weighted (2^(v+1)) t k=q := weights_recover ha ok.1
    refine ⟨k,(weights_allowed ha ht odd k).mp ?_,?_⟩
    · rw [rep]; exact ok
    · rw [rep]; exact eq
  · rintro ⟨k,h,rfl⟩
    exact (realize_parameter ht odd hs hc ((weights_allowed ha ht odd _).mpr h)).2

theorem interior_count {a t : ℕ} (ha : 0<a) (ht : 0<t) (c : ℕ) (k : ℤ → ℕ) {d : ℤ}
    (lo : 1 ≤ d) (hi : d<(a*t:ℕ)) :
    (profile a t c (weighted a t k)).count d =
      if d∈multiples a t then c+k d else 2*c := by
  have interiorOne : (FixedTransport.interior (a*t)).count d=1 := Multiset.count_eq_one_of_mem
    (Multiset.coe_nodup.mpr ((labels_order 1 (a*t-1)).imp ne_of_lt)) ((lower_mem (Nat.mul_pos ha ht) d).mpr ⟨lo,hi⟩)
  simp only [profile,outside,Multiset.count_nsmul,Multiset.count_add,Multiset.count_sub,full_count,weight_count ha,
    if_pos (And.intro lo hi.le),interiorOne]
  by_cases hd : d∈multiples a t
  · simp [Multiset.count_eq_one_of_mem (multiples_nodup ha) hd,hd]
  · simp [hd,Nat.two_mul]

theorem width {v t s c : ℕ} (ht : 0<t) (odd : Odd t) (hs : 0<s) (hc : 0<c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) :
    let a := 2^(v+1)
    let B := a*t
    (Nat.digits (B+1) (integer a t s c q)).length=2*s+c*(2*B-t)+q.card := by
  let a := 2^(v+1)
  let B := a*t
  have ha : 0<a := by dsimp [a]; positivity
  have bge : t ≤ B := by dsimp [B]; exact Nat.le_mul_of_pos_left _ ha
  have splitting := congrArg Multiset.card (split_standard ha ht c)
  simp only [Multiset.card_add,Multiset.card_nsmul,multiples_card,FixedTransport.interior,lower,Multiset.coe_card,labels_length] at splitting
  change (outside a t c).card+c*(t-1)=c*(B-1) at splitting
  have apart : (outside a t c).card=c*(B-t) := by
    have dist : B-1=(B-t)+(t-1) := by omega
    rw [dist,Nat.mul_add] at splitting
    omega
  have h := congrArg Multiset.card (realize_parameter ht odd hs hc ok).1
  simp only [hist,KaprekarNatural.digits,outer,profile,Multiset.coe_card,List.length_map,Multiset.card_add,
    Multiset.card_nsmul,Multiset.card_singleton,Nat.mul_one,full,labels_length] at h
  change _=s+(c*B+((outside a t c).card+q.card))+s at h
  rw [apart] at h
  have ar : 2*B-t=B+(B-t) := by omega
  dsimp only
  change _=2*s+c*(2*B-t)+q.card
  rw [ar,Nat.mul_add]
  omega

end OddFixedClassification
