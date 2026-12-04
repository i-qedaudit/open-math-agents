import ElevenFixedInteger

/-! Primitivity of the classified fixed points and its ordinary digit meaning. -/
namespace ElevenFixedPrimitive
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences
open DyadicFixedNatural ElevenFixedCore ElevenFixedInteger

theorem core_iff {c e : ℕ} (hc : 0 < c) (he : 0 < e) :
    properCore 10 (core c e) ↔ Nat.Coprime c e := by
  constructor
  · intro h
    apply h.2 (Nat.gcd c e)
    intro j lo hi
    rw [core_digit _ _ _ hi]
    have one := Nat.gcd_dvd_left c e
    have two := Nat.gcd_dvd_right c e
    have both : Nat.gcd c e ∣ min c e := by cases le_total c e with
      | inl h => simpa only [min_eq_left h] using one
      | inr h => simpa only [min_eq_right h] using two
    have plus := dvd_add one both
    have minus := Nat.dvd_sub (dvd_add one two) both
    have middle := dvd_mul_of_dvd_right one 2
    interval_cases j <;> simp only [digitCopies] <;> assumption
  · intro cop
    refine ⟨fun _ lo hi => core_positive hc he lo hi,?_⟩
    intro d common
    have u := common 4 (by decide) (by decide)
    have v := common 10 (by decide) (by decide)
    rw [core_digit _ _ 4 (by decide)] at u
    rw [core_digit _ _ 10 (by decide)] at v
    exact Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd v u)

theorem primitive_iff {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) :
    primitiveProper 11 (number11 s c e) ↔ s=1 ∧ Nat.Coprime c e := by
  have form := (realize hs hc he).2.1
  constructor
  · rintro ⟨y,bd,proper,h⟩
    change bounded 10 (asc y) at bd
    change properCore 10 y at proper
    change hist 10 (number11 s c e)={0}+y+{(10:ℤ)} at h
    have absent : y.count 0=0 := Multiset.count_eq_zero_of_notMem (fun z => by
      have := bd 0 ((Multiset.mem_sort _).mpr z); omega)
    have zeros := (member hs hc he).1.2.1
    change (hist 10 (number11 s c e)).count 0=s at zeros
    rw [h] at zeros
    have one : s=1 := by simpa [absent] using zeros.symm
    refine ⟨one,?_⟩
    rw [form,one] at h
    have both : ({0}:Bag)+core c e+{(10:ℤ)}={0}+y+{(10:ℤ)} := by simpa [outer] using h
    have same : core c e=y := add_left_cancel (add_right_cancel both)
    apply (core_iff hc he).mp
    rwa [same]
  · rintro ⟨rfl,cop⟩
    exact ⟨core c e,(prepared hc he).1,(core_iff hc he).mpr cop,by simpa [outer] using form⟩

theorem regular_of_primitive {B n : ℕ} (bp : 0 < B) (proper : primitiveProper (B+1) n) : regular B n := by
  obtain ⟨x,bd,h,eq⟩ := proper
  change bounded B (asc x) at bd
  change properCore B x at h
  change hist B n={0}+x+{(B:ℤ)} at eq
  have z : x.count 0=0 := Multiset.count_eq_zero_of_notMem (fun hit => by
    have := bd 0 ((Multiset.mem_sort _).mpr hit); omega)
  have mx := h.1 B bp le_rfl
  refine ⟨?_,?_⟩
  · intro j lo hi
    by_cases zero : j=0
    · subst j; simp [eq,z,show (0:ℤ)≠(B:ℤ) by omega]
    · have p := h.1 j.toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg lo] at p
      rw [eq,Multiset.count_add,Multiset.count_add]
      omega
  · simp only [eq,Multiset.count_add,Multiset.count_singleton,z,
      if_neg (by omega : (0:ℤ)≠(B:ℤ)),if_neg (by omega : (B:ℤ)≠0)]
    omega

theorem primitive_points (n : ℕ) :
    (primitiveProper 11 n ∧ step 11 n=n) ↔
    ∃ c e : ℕ, 0 < c ∧ 0 < e ∧ Nat.Coprime c e ∧ n=number11 1 c e := by
  constructor
  · rintro ⟨prim,fix⟩
    obtain ⟨s,c,e,hs,hc,he,rfl⟩ := (all_fixed n).mp ⟨regular_of_primitive (B:=10) (by decide) prim,fix⟩
    obtain ⟨rfl,cop⟩ := (primitive_iff hs hc he).mp prim
    exact ⟨c,e,hc,he,cop,rfl⟩
  · rintro ⟨c,e,hc,he,cop,rfl⟩
    exact ⟨(primitive_iff (by decide) hc he).mpr ⟨rfl,cop⟩,(member (by decide) hc he).2.2⟩

end ElevenFixedPrimitive
