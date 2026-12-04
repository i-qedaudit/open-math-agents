import TwentyOneFixedInteger
import ElevenFixedPrimitive

/-! Primitivity of the classified fixed points and its ordinary digit meaning. -/
namespace TwentyOneFixedPrimitive
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences
open DyadicFixedNatural TwentyOneFixedCore TwentyOneFixedInteger

theorem core_iff {c e : ℕ} (hc : 0 < c) (he : 0 < e) :
    properCore 20 (core c e) ↔ Nat.Coprime c e := by
  constructor
  · intro h
    apply h.2 (Nat.gcd c e)
    intro j lo hi
    rw [core_digit _ _ _ hi]
    have one := Nat.gcd_dvd_left c e
    have two := Nat.gcd_dvd_right c e
    have deficit := Nat.dvd_sub one two
    have middle := dvd_mul_of_dvd_right one 2
    have cut := Nat.dvd_sub middle deficit
    have raised := dvd_add two deficit
    interval_cases j <;> simp only [digitCopies] <;> assumption
  · intro cop
    refine ⟨fun _ lo hi => core_positive hc he lo hi,?_⟩
    intro d common
    have u := common 4 (by decide) (by decide)
    have v := common 20 (by decide) (by decide)
    rw [core_digit _ _ 4 (by decide)] at u
    rw [core_digit _ _ 20 (by decide)] at v
    exact Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd v u)

theorem primitive_iff {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) :
    primitiveProper 21 (number21 s c e) ↔ s=1 ∧ Nat.Coprime c e := by
  have form := (realize (e:=e) hs hc).2.1
  constructor
  · rintro ⟨y,bd,proper,h⟩
    change bounded 20 (asc y) at bd
    change properCore 20 y at proper
    change hist 20 (number21 s c e)={0}+y+{(20:ℤ)} at h
    have absent : y.count 0=0 := Multiset.count_eq_zero_of_notMem (fun z => by
      have := bd 0 ((Multiset.mem_sort _).mpr z); omega)
    have zeros := (member hs hc he).1.2.1
    change (hist 20 (number21 s c e)).count 0=s at zeros
    rw [h] at zeros
    have one : s=1 := by simpa [absent] using zeros.symm
    refine ⟨one,?_⟩
    rw [form,one] at h
    have both : ({0}:Bag)+core c e+{(20:ℤ)}={0}+y+{(20:ℤ)} := by simpa [outer] using h
    have same : core c e=y := add_left_cancel (add_right_cancel both)
    apply (core_iff hc he).mp
    rwa [same]
  · rintro ⟨rfl,cop⟩
    exact ⟨core c e,(prepared (e:=e) hc).1,(core_iff hc he).mpr cop,by simpa [outer] using form⟩

theorem primitive_points (n : ℕ) :
    (primitiveProper 21 n ∧ step 21 n=n) ↔
    ∃ c e : ℕ, 0 < c ∧ 0 < e ∧ Nat.Coprime c e ∧ n=number21 1 c e := by
  constructor
  · rintro ⟨prim,fix⟩
    obtain ⟨s,c,e,hs,hc,he,rfl⟩ := (all_fixed n).mp ⟨ElevenFixedPrimitive.regular_of_primitive (B:=20) (by decide) prim,fix⟩
    obtain ⟨rfl,cop⟩ := (primitive_iff hs hc he).mp prim
    exact ⟨c,e,hc,he,cop,rfl⟩
  · rintro ⟨c,e,hc,he,cop,rfl⟩
    exact ⟨(primitive_iff (by decide) hc he).mpr ⟨rfl,cop⟩,(member (by decide) hc he).2.2⟩

theorem single_four (c : ℕ) (hc : 0 < c) :
    primitiveProper 21 (number21 1 c 1) ∧ step 21 (number21 1 c 1)=number21 1 c 1 ∧
    count 20 (number21 1 c 1) 4=1 ∧ (Nat.digits 21 (number21 1 c 1)).length=12+25*c := by
  have mem := member (s:=1) (by decide) hc (by decide : 0 < 1)
  refine ⟨(primitive_iff (by decide) hc (by decide)).mpr ⟨rfl,Nat.coprime_one_right c⟩,
    mem.2.2,mem.2.1,?_⟩
  rw [width (by decide) hc]
  omega

end TwentyOneFixedPrimitive
