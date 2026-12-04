import ElevenFixedCore
import DyadicFixedClassification

/-! Complete classification of ordinary regular fixed integers in base eleven. -/
namespace ElevenFixedInteger
open KaprekarDigits LiftCore LiftBags OddFixedFrame OddFixedConsequences DyadicFixedNatural
open DyadicFixedClassification TripleFixedView ElevenFixedShape ElevenFixedCore

theorem digit {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) (j : ℕ) (hi : j ≤ 10) :
    count 10 (number11 s c e) j=(if j=0 then s else 0)+digitCopies c e j+(if j=10 then s else 0) := by
  unfold count
  rw [(realize hs hc he).2.1]
  simp only [outer,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,core_digit c e j hi]
  by_cases z : j=0
  · subst j; simp
  · by_cases t : j=10
    · subst j; simp
    · simp [z,t,show (j:ℤ)≠10 by omega]

theorem member {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) :
    index 10 s c (number11 s c e) ∧ count 10 (number11 s c e) 4=e ∧
    step 11 (number11 s c e)=number11 s c e := by
  let n := number11 s c e
  have h (j : ℕ) (hi : j ≤ 10) := digit hs hc he j hi
  have z : count 10 n 0=s := by simpa [digitCopies] using h 0 (by decide)
  have t : count 10 n 10=s+c := by simpa [digitCopies,Nat.add_comm] using h 10 (by decide)
  have fourth : count 10 n 4=e := by simpa [digitCopies] using h 4 (by decide)
  refine ⟨⟨⟨?_,?_⟩,z,t⟩,fourth,(realize hs hc he).2.2⟩
  · intro j lo hi
    by_cases zero : j=0
    · subst j
      change 0 < count 10 n 0
      rwa [z]
    · let i := j.toNat
      have lim : i ≤ 10 := by dsimp [i]; omega
      have pos := core_positive hc he (j:=i) (by dsimp [i]; omega) lim
      rw [core_digit c e i lim] at pos
      have hi' := h i lim
      change 0 < (hist 10 n).count j
      rw [← Int.toNat_of_nonneg lo]
      change 0 < count 10 (number11 s c e) i
      omega
  · change count 10 n 0 < count 10 n 10
    omega

theorem interior {n : ℕ} (reg : regular 10 n) (fix : step 11 n=n) {j : ℕ} (lo : 0 < j) (hi : j < 10) :
    count 10 n j=digitCopies (excess 10 n) (count 10 n 4) j := by
  have shape := lower_shape reg fix
  dsimp only at shape
  have mid : count 10 n 5=2*excess 10 n := (rules (m:=5) (by decide) reg fix).central
  have h (i : ℕ) (ip : 0 < i) (ib : i < 10) : count 10 n (10-i)=count 10 n i :=
    symmetric (m:=5) (by decide) reg fix ip ib
  have h₁ : count 10 n 9=count 10 n 1 := h 1 (by decide) (by decide)
  have h₂ : count 10 n 8=count 10 n 2 := h 2 (by decide) (by decide)
  have h₃ : count 10 n 7=count 10 n 3 := h 3 (by decide) (by decide)
  have h₄ : count 10 n 6=count 10 n 4 := h 4 (by decide) (by decide)
  interval_cases j <;> simp only [digitCopies] <;> omega

private theorem hist_ext {n p : ℕ} (h : ∀ j : ℕ, j ≤ 10 → count 10 n j=count 10 p j) :
    hist 10 n=hist 10 p := by
  apply Multiset.ext.mpr
  intro d
  by_cases ok : 0 ≤ d ∧ d ≤ 10
  · have same := h d.toNat (by omega)
    simpa only [count,Int.toNat_of_nonneg ok.1] using same
  · have none (k : ℕ) : d∉hist 10 k := fun present => by
      have lim := KaprekarNatural.valid_digits (b:=11) (by decide) k d present
      omega
    rw [Multiset.count_eq_zero_of_notMem (none n),Multiset.count_eq_zero_of_notMem (none p)]

theorem representation {n : ℕ} (reg : regular 10 n) (fix : step 11 n=n) :
    n=number11 (count 10 n 0) (excess 10 n) (count 10 n 4) := by
  let s := count 10 n 0
  let c := excess 10 n
  let e := count 10 n 4
  have hs : 0 < s := reg.1 0 (by decide) (by decide)
  have lt : s < count 10 n 10 := reg.2
  have hc : 0 < c := by dsimp [c,excess,s] at *; omega
  have he : 0 < e := reg.1 4 (by decide) (by decide)
  have endcount : count 10 n 10=s+c := by dsimp [c,excess,s] at *; omega
  have hh : hist 10 n=hist 10 (number11 s c e) := by
    apply hist_ext
    intro j hi
    rw [digit hs hc he j hi]
    by_cases z : j=0
    · subst j; simp [s,digitCopies]
    · by_cases t : j=10
      · subst j; simpa [digitCopies,Nat.add_comm] using endcount
      · simpa [z,t] using interior reg fix (j:=j) (by omega) (by omega)
  have made := realize hs hc he
  have old := (NineFixedCore.necessary (B:=10) (by decide) hs (prepared hc he).1 (hh.trans made.2.1) fix).2.2
  exact digits_inj (B:=10) (old.trans made.1.symm)

theorem classification {s c n : ℕ} (hs : 0 < s) (hc : 0 < c) :
    (index 10 s c n ∧ step 11 n=n) ↔ ∃! e : ℕ, 0 < e ∧ n=number11 s c e := by
  constructor
  · rintro ⟨idx,fix⟩
    have val := representation idx.1 fix
    have ex : excess 10 n=c := by unfold excess; rw [idx.2.1,idx.2.2]; omega
    rw [idx.2.1,ex] at val
    refine ⟨count 10 n 4,⟨idx.1.1 4 (by decide) (by decide),val⟩,?_⟩
    rintro e ⟨he,rfl⟩
    exact (member hs hc he).2.1.symm
  · rintro ⟨e,⟨he,rfl⟩,_⟩
    have h := member hs hc he
    exact ⟨h.1,h.2.2⟩

theorem all_fixed (n : ℕ) : (regular 10 n ∧ step 11 n=n) ↔
    ∃ s c e : ℕ, 0 < s ∧ 0 < c ∧ 0 < e ∧ n=number11 s c e := by
  constructor
  · rintro ⟨reg,fix⟩
    have lt : count 10 n 0 < count 10 n 10 := reg.2
    exact ⟨_,_,_,reg.1 0 (by decide) (by decide),by unfold excess; omega,
      reg.1 4 (by decide) (by decide),representation reg fix⟩
  · rintro ⟨s,c,e,hs,hc,he,rfl⟩
    have h := member hs hc he
    exact ⟨h.1.1,h.2.2⟩

theorem width {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) :
    (Nat.digits 11 (number11 s c e)).length=2*s+9*c+4*e+2*min c e := by
  have size := congrArg Multiset.card (realize hs hc he).2.1
  simp only [hist,KaprekarNatural.digits,Multiset.coe_card,List.length_map,outer,ElevenFixedCore.core,
    OddFixedPairs.halves,ElevenFixedCore.lower,ElevenAlignedRows.word,Multiset.card_add,
    Multiset.card_nsmul,Multiset.card_singleton,Multiset.card_map,List.length_append,List.length_replicate] at size
  norm_num only [Nat.mul_one] at size
  omega

end ElevenFixedInteger
