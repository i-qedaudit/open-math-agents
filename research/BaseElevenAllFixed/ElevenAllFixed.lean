import ElevenSpecialParameters
import ElevenFixedWidths

/-! Every ordinary base-eleven Kaprekar fixed point, and the exact special count by width. -/
namespace ElevenAllFixed
open KaprekarDigits KaprekarNatural OddFixedFrame OddFixedConsequences
open ElevenSpecialCatalogue ElevenSpecialRegular ElevenSpecialParameters ElevenSpecialNumbers

def specialFixed (n : ℕ) : Prop := 0 < n ∧ step 11 n=n ∧ ¬regular 10 n

theorem special_iff (n : ℕ) : specialFixed n ↔ ∃! i : Index, n=point i := by
  constructor
  · rintro ⟨hn,fx,sp⟩
    obtain ⟨rs,m,z,pos,cat,per,bal⟩ := shapes hn fx
    rcases alternatives cat with reg|exc
    · exact (sp (regular_of_pattern pos per reg)).elim
    · obtain ⟨i,eq⟩ := parameters bal exc
      have same := (properties i).2.2 n (eq ▸ per) fx
      exact ⟨i,same,fun j hj => injective (hj.symm.trans same)⟩
  · rintro ⟨i,rfl,_⟩
    exact ⟨positive i,(properties i).2.1,special i⟩

theorem classification (n : ℕ) : step 11 n=n ↔ n=0 ∨ (∃ i : Index, n=point i) ∨
    ∃ s c e : ℕ, 0 < s ∧ 0 < c ∧ 0 < e ∧ n=ElevenFixedCore.number11 s c e := by
  constructor
  · intro fx
    by_cases zero : n=0
    · exact Or.inl zero
    right
    by_cases reg : regular 10 n
    · exact Or.inr ((ElevenFixedInteger.all_fixed n).mp ⟨reg,fx⟩)
    · exact Or.inl (((special_iff n).mp ⟨by omega,fx,reg⟩).exists)
  · rintro (rfl|⟨i,rfl⟩|h)
    · simp [step,sortedDigits]
    · exact (properties i).2.1
    · exact ((ElevenFixedInteger.all_fixed n).mpr h).2

def atWidth (w : ℕ) := {n : ℕ | specialFixed n ∧ (Nat.digits 11 n).length=w}

def indices (w : ℕ) : Finset Index :=
  (if w=2 then {Index.two} else ∅) ∪
    (if 8 ≤ w ∧ 4 ∣ w then {Index.four ((w-8)/4)} else ∅) ∪
    (if 0 < w ∧ 9 ∣ w then {Index.nine (w/9-1)} else ∅)

theorem index_member (i : Index) (w : ℕ) : i ∈ indices w ↔ width i=w := by
  cases i <;> unfold indices width <;> split_ifs <;> simp <;> omega

theorem enumeration (w : ℕ) : atWidth w=↑((indices w).image point) := by
  ext n
  constructor
  · rintro ⟨sp,len⟩
    obtain ⟨i,rfl,_⟩ := (special_iff n).mp sp
    exact Finset.mem_image.mpr ⟨i,(index_member i w).mpr ((digit_length i).symm.trans len),rfl⟩
  · intro hn
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hn
    exact ⟨⟨positive i,(properties i).2.1,special i⟩,(digit_length i).trans ((index_member i w).mp mem)⟩

/-- At width two there is one special integer. Beyond this the progressions
    contribute independently, so widths divisible by 36 have two. -/
theorem count (w : ℕ) : (atWidth w).ncard=
    (if w=2 then 1 else 0)+(if 8 ≤ w ∧ 4 ∣ w then 1 else 0)+(if 0 < w ∧ 9 ∣ w then 1 else 0) := by
  rw [enumeration,Set.ncard_coe_finset,Finset.card_image_of_injective _ injective]
  unfold indices
  split_ifs <;> simp

theorem overlap (w : ℕ) : (atWidth w).ncard=2 ↔ 0 < w ∧ 36 ∣ w := by
  rw [count]
  split_ifs <;> omega

/-- The ordinary map has a positive fixed point at all widths from 23 onward. -/
theorem positive_width (w : ℕ) : (∃ n : ℕ, 0 < n ∧ step 11 n=n ∧ (Nat.digits 11 n).length=w) ↔
    w=2 ∨ (8 ≤ w ∧ 4 ∣ w) ∨ (0 < w ∧ 9 ∣ w) ∨ (17 ≤ w ∧ Odd w) ∨ (26 ≤ w ∧ Even w) := by
  constructor
  · rintro ⟨n,hn,fx,len⟩
    by_cases reg : regular 10 n
    · have possible := (ElevenFixedWidths.regular_widths w).mp ⟨n,reg,fx,len⟩
      rcases possible with h|h <;> simp only [Nat.odd_iff,Nat.even_iff] at * <;> omega
    · obtain ⟨i,rfl,_⟩ := (special_iff n).mp ⟨hn,fx,reg⟩
      have wd := (digit_length i).symm.trans len
      cases i <;> simp only [width] at wd <;> omega
  · rintro (h|h|h|h)
    · exact ⟨point .two,positive _,(properties _).2.1,(digit_length _).trans h.symm⟩
    · let i := Index.four ((w-8)/4)
      refine ⟨point i,positive _,(properties _).2.1,(digit_length _).trans ?_⟩
      change 8+4*((w-8)/4)=w
      omega
    · let i := Index.nine (w/9-1)
      refine ⟨point i,positive _,(properties _).2.1,(digit_length _).trans ?_⟩
      change 9*(w/9-1+1)=w
      omega
    · have rwid : ElevenFixedWidths.regularWidth w := by
        apply (ElevenFixedWidths.regular_widths w).mpr
        rcases h with h|h
        · left
          refine ⟨(w-17)/2,?_⟩
          simp only [Nat.odd_iff] at h
          omega
        · right
          refine ⟨(w-26)/2,?_⟩
          simp only [Nat.even_iff] at h
          omega
      obtain ⟨n,reg,fx,len⟩ := rwid
      refine ⟨n,?_,fx,len⟩
      by_contra! bad
      have zero : n=0 := by omega
      rw [zero] at len
      simp at len
      rcases h with h|h <;> omega

theorem last_missing : IsGreatest {w : ℕ | ¬ ∃ n : ℕ, 0 < n ∧ step 11 n=n ∧
    (Nat.digits 11 n).length=w} 22 := by
  constructor
  · change ¬ ∃ n : ℕ, 0 < n ∧ step 11 n=n ∧ (Nat.digits 11 n).length=22
    rw [positive_width]
    decide
  · intro w hw
    change ¬ ∃ n : ℕ, 0 < n ∧ step 11 n=n ∧ (Nat.digits 11 n).length=w at hw
    rw [positive_width] at hw
    simp only [Nat.odd_iff,Nat.even_iff] at hw
    omega

end ElevenAllFixed
