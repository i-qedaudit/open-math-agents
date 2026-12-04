import TwentyOneFixedPrimitive
import TwentyOneWidthArithmetic

/-! Exact ordinary and primitive proper widths in base twenty-one. -/
namespace TwentyOneFixedWidths
open KaprekarDigits LiftRegular OddFixedConsequences TwentyOneFixedCore TwentyOneFixedInteger TwentyOneFixedPrimitive
open TwentyOneWidthArithmetic

def regularWidth (w : ℕ) := ∃ n : ℕ, regular 20 n ∧ step 21 n=n ∧ (Nat.digits 21 n).length=w

def primitiveWidth (w : ℕ) := ∃ n : ℕ, primitiveProper 21 n ∧ step 21 n=n ∧ (Nat.digits 21 n).length=w

theorem regular_widths (w : ℕ) : regularWidth w ↔
    (∃ k : ℕ, w=37+2*k) ∨ ∃ k : ℕ, w=62+2*k := by
  constructor
  · rintro ⟨n,reg,fix,size⟩
    obtain ⟨s,c,e,hs,hc,he,rfl⟩ := (all_fixed n).mp ⟨reg,fix⟩
    have shape := size.symm.trans (width (e:=e) hs hc)
    by_cases odd : c%2=1
    · exact Or.inl ⟨(w-37)/2,by omega⟩
    · exact Or.inr ⟨(w-62)/2,by omega⟩
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
    · have h := member (s:=k+1) (c:=1) (e:=1) (by omega) (by decide) (by decide)
      have sz := width (s:=k+1) (c:=1) (e:=1) (by omega) (by decide)
      exact ⟨_,h.1.1,h.2.2,by omega⟩
    · have h := member (s:=k+1) (c:=2) (e:=1) (by omega) (by decide) (by decide)
      have sz := width (s:=k+1) (c:=2) (e:=1) (by omega) (by decide)
      exact ⟨_,h.1.1,h.2.2,by omega⟩

theorem primitive_linear (w : ℕ) : primitiveWidth w ↔ possible w := by
  constructor
  · rintro ⟨n,prim,fix,size⟩
    obtain ⟨c,e,hc,he,cop,rfl⟩ := (primitive_points n).mp ⟨prim,fix⟩
    have shape := size.symm.trans (width (e:=e) (by decide : 0 < 1) hc)
    by_cases big : c ≤ e
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le big
      exact ⟨c,t,hc,Nat.coprime_self_add_right.mp cop,Or.inl (by omega)⟩
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge big)
      exact ⟨e,t,he,Nat.coprime_self_add_right.mp cop.symm,Or.inr (by omega)⟩
  · rintro ⟨k,t,hk,cop,h|h⟩
    · have he : 0 < k+t := by omega
      have point := (primitive_points _).mpr ⟨k,k+t,hk,he,Nat.coprime_self_add_right.mpr cop,rfl⟩
      have sz := width (e:=k+t) (by decide : 0 < 1) hk
      exact ⟨_,point.1,point.2,by omega⟩
    · have hc : 0 < k+t := by omega
      have point := (primitive_points _).mpr ⟨k+t,k,hc,hk,(Nat.coprime_self_add_right.mpr cop).symm,rfl⟩
      have sz := width (e:=k) (by decide : 0 < 1) hc
      exact ⟨_,point.1,point.2,by omega⟩

theorem primitive_complement (w : ℕ) : primitiveWidth w ↔ w∉missing :=
  (primitive_linear w).trans (complement w)

theorem last_missing : (¬ primitiveWidth 488) ∧ ∀ w : ℕ, 489 ≤ w → primitiveWidth w :=
  ⟨fun h => conductor.1 ((primitive_linear 488).mp h),
    fun w hw => (primitive_linear w).mpr (conductor.2 w hw)⟩

end TwentyOneFixedWidths
