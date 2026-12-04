import TwentyOneFixedCore
import TwentyOneFixedShape
import DyadicFixedClassification

/-! Complete classification of ordinary regular fixed integers in base twenty-one. -/
namespace TwentyOneFixedInteger
open KaprekarDigits LiftCore LiftBags OddFixedFrame OddFixedConsequences DyadicFixedNatural
open DyadicFixedClassification TripleFixedView TwentyOneFixedShape TwentyOneFixedCore

theorem digit {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (j : ℕ) (hi : j ≤ 20) :
    count 20 (number21 s c e) j=(if j=0 then s else 0)+digitCopies c e j+(if j=20 then s else 0) := by
  unfold count
  rw [(realize (e:=e) hs hc).2.1]
  simp only [outer,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,core_digit c e j hi]
  by_cases z : j=0
  · subst j; simp
  · by_cases t : j=20
    · subst j; simp
    · simp [z,t,show (j:ℤ)≠20 by omega]

theorem member {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) :
    index 20 s c (number21 s c e) ∧ count 20 (number21 s c e) 4=e ∧
    step 21 (number21 s c e)=number21 s c e := by
  let n := number21 s c e
  have h (j : ℕ) (hi : j ≤ 20) := digit hs hc (e:=e) j hi
  have z : count 20 n 0=s := by simpa [digitCopies] using h 0 (by decide)
  have t : count 20 n 20=s+c := by simpa [digitCopies,Nat.add_comm] using h 20 (by decide)
  have fourth : count 20 n 4=e := by simpa [digitCopies] using h 4 (by decide)
  refine ⟨⟨⟨?_,?_⟩,z,t⟩,fourth,(realize (e:=e) hs hc).2.2⟩
  · intro j lo hi
    by_cases zero : j=0
    · subst j
      change 0 < count 20 n 0
      rwa [z]
    · let i := j.toNat
      have lim : i ≤ 20 := by dsimp [i]; omega
      have pos := core_positive hc he (j:=i) (by dsimp [i]; omega) lim
      rw [core_digit c e i lim] at pos
      have hi' := h i lim
      change 0 < (hist 20 n).count j
      rw [← Int.toNat_of_nonneg lo]
      change 0 < count 20 (number21 s c e) i
      omega
  · change count 20 n 0 < count 20 n 20
    omega

theorem interior {n : ℕ} (reg : regular 20 n) (fix : step 21 n=n) {j : ℕ} (lo : 0 < j) (hi : j < 20) :
    count 20 n j=digitCopies (excess 20 n) (count 20 n 4) j := by
  have shape := lower_shape reg fix
  dsimp only at shape
  have mid : count 20 n 10=2*excess 20 n := (rules (m:=10) (by decide) reg fix).central
  have h (i : ℕ) (ip : 0 < i) (ib : i < 20) : count 20 n (20-i)=count 20 n i :=
    symmetric (m:=10) (by decide) reg fix ip ib
  have h1 : count 20 n 19=count 20 n 1 := h 1 (by decide) (by decide)
  have h2 : count 20 n 18=count 20 n 2 := h 2 (by decide) (by decide)
  have h3 : count 20 n 17=count 20 n 3 := h 3 (by decide) (by decide)
  have h4 : count 20 n 16=count 20 n 4 := h 4 (by decide) (by decide)
  have h5 : count 20 n 15=count 20 n 5 := h 5 (by decide) (by decide)
  have h6 : count 20 n 14=count 20 n 6 := h 6 (by decide) (by decide)
  have h7 : count 20 n 13=count 20 n 7 := h 7 (by decide) (by decide)
  have h8 : count 20 n 12=count 20 n 8 := h 8 (by decide) (by decide)
  have h9 : count 20 n 11=count 20 n 9 := h 9 (by decide) (by decide)
  interval_cases j <;> simp only [digitCopies] <;> omega

private theorem hist_ext {n p : ℕ} (h : ∀ j : ℕ, j ≤ 20 → count 20 n j=count 20 p j) :
    hist 20 n=hist 20 p := by
  apply Multiset.ext.mpr
  intro d
  by_cases ok : 0 ≤ d ∧ d ≤ 20
  · have same := h d.toNat (by omega)
    simpa only [count,Int.toNat_of_nonneg ok.1] using same
  · have none (k : ℕ) : d∉hist 20 k := fun present => by
      have lim := KaprekarNatural.valid_digits (b:=21) (by decide) k d present
      omega
    rw [Multiset.count_eq_zero_of_notMem (none n),Multiset.count_eq_zero_of_notMem (none p)]

theorem representation {n : ℕ} (reg : regular 20 n) (fix : step 21 n=n) :
    n=number21 (count 20 n 0) (excess 20 n) (count 20 n 4) := by
  let s := count 20 n 0
  let c := excess 20 n
  let e := count 20 n 4
  have hs : 0 < s := reg.1 0 (by decide) (by decide)
  have lt : s < count 20 n 20 := reg.2
  have hc : 0 < c := by dsimp [c,excess,s] at *; omega
  have he : 0 < e := reg.1 4 (by decide) (by decide)
  have endcount : count 20 n 20=s+c := by dsimp [c,excess,s] at *; omega
  have hh : hist 20 n=hist 20 (number21 s c e) := by
    apply hist_ext
    intro j hi
    rw [digit hs hc (e:=e) j hi]
    by_cases z : j=0
    · subst j; simp [s,digitCopies]
    · by_cases t : j=20
      · subst j; simpa [digitCopies,Nat.add_comm] using endcount
      · simpa [z,t] using interior reg fix (j:=j) (by omega) (by omega)
  have made := realize (e:=e) hs hc
  have old := (NineFixedCore.necessary (B:=20) (by decide) hs (prepared (e:=e) hc).1 (hh.trans made.2.1) fix).2.2
  exact digits_inj (B:=20) (old.trans made.1.symm)

theorem classification {s c n : ℕ} (hs : 0 < s) (hc : 0 < c) :
    (index 20 s c n ∧ step 21 n=n) ↔ ∃! e : ℕ, 0 < e ∧ n=number21 s c e := by
  constructor
  · rintro ⟨idx,fix⟩
    have val := representation idx.1 fix
    have ex : excess 20 n=c := by unfold excess; rw [idx.2.1,idx.2.2]; omega
    rw [idx.2.1,ex] at val
    refine ⟨count 20 n 4,⟨idx.1.1 4 (by decide) (by decide),val⟩,?_⟩
    rintro e ⟨he,rfl⟩
    exact (member hs hc he).2.1.symm
  · rintro ⟨e,⟨he,rfl⟩,_⟩
    have h := member hs hc he
    exact ⟨h.1,h.2.2⟩

theorem all_fixed (n : ℕ) : (regular 20 n ∧ step 21 n=n) ↔
    ∃ s c e : ℕ, 0 < s ∧ 0 < c ∧ 0 < e ∧ n=number21 s c e := by
  constructor
  · rintro ⟨reg,fix⟩
    have lt : count 20 n 0 < count 20 n 20 := reg.2
    exact ⟨_,_,_,reg.1 0 (by decide) (by decide),by unfold excess; omega,
      reg.1 4 (by decide) (by decide),representation reg fix⟩
  · rintro ⟨s,c,e,hs,hc,he,rfl⟩
    have h := member hs hc he
    exact ⟨h.1.1,h.2.2⟩

theorem width {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) :
    (Nat.digits 21 (number21 s c e)).length=2*s+31*c+4*e-6*(c-e) := by
  have card : (lower c e).card=14*c+2*e-3*(c-e) := by
    change (fill (fun j : ℤ => digitCopies c e j.toNat) (labels 1 9)).length=_
    norm_num [fill,labels,Int.toNat,digitCopies]
    omega
  have size := congrArg Multiset.card (realize (e:=e) hs hc).2.1
  simp only [hist,KaprekarNatural.digits,Multiset.coe_card,List.length_map,outer,TwentyOneFixedCore.core,
    OddFixedPairs.halves,Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,
    Multiset.card_map,Nat.mul_one] at size
  change (Nat.digits 21 (number21 s c e)).length=s+((lower c e).card+2*c+(lower c e).card+c)+s at size
  rw [card] at size
  omega

end TwentyOneFixedInteger
