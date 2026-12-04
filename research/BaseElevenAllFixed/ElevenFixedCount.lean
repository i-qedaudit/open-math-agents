import ElevenAllFixed

/-! A collision-free enumeration and exact count of all positive fixed integers, at every width. -/
namespace ElevenFixedCount
open KaprekarDigits OddFixedConsequences ElevenFixedCore ElevenFixedInteger
open ElevenSpecialNumbers ElevenAllFixed

abbrev Triple := ℕ × ℕ × ℕ

def regularNumber (p : Triple) := number11 p.1 p.2.1 p.2.2
def regularWidthOf (p : Triple) := 2*p.1+9*p.2.1+4*p.2.2+2*min p.2.1 p.2.2

def parametersAt (w : ℕ) : Finset Triple :=
  let r := Finset.range (w+1)
  (r.product (r.product r)).filter fun p =>
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ regularWidthOf p=w

theorem mem_parameters (w : ℕ) (p : Triple) : p ∈ parametersAt w ↔
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ regularWidthOf p=w := by
  unfold parametersAt
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨hs,hc,he,sz⟩
    refine ⟨?_,hs,hc,he,sz⟩
    unfold regularWidthOf at sz
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩⟩

theorem regular_inj (w : ℕ) : Set.InjOn regularNumber ↑(parametersAt w) := by
  rintro ⟨s,c,e⟩ ha ⟨u,v,f⟩ hb same
  obtain ⟨hs,hc,he,_⟩ := (mem_parameters w _).mp ha
  obtain ⟨hu,hv,hf,_⟩ := (mem_parameters w _).mp hb
  have a := member hs hc he
  have b := member hu hv hf
  change number11 s c e=number11 u v f at same
  change DyadicFixedClassification.index 10 s c (number11 s c e) ∧
    DyadicFixedNatural.count 10 (number11 s c e) 4=e ∧ _ at a
  rw [same] at a
  have eqs : s=u := a.1.2.1.symm.trans b.1.2.1
  have sums : s+c=u+v := a.1.2.2.symm.trans b.1.2.2
  have eqf : e=f := a.2.1.symm.trans b.2.1
  have eqc : c=v := by omega
  exact Prod.ext eqs (Prod.ext eqc eqf)

def fixedAt (w : ℕ) := {n : ℕ | 0 < n ∧ step 11 n=n ∧ (Nat.digits 11 n).length=w}

theorem separation (w : ℕ) : Disjoint ((indices w).image point) ((parametersAt w).image regularNumber) := by
  apply Finset.disjoint_left.mpr
  intro n hn hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨⟨s,c,e⟩,h,eq⟩ := Finset.mem_image.mp hr
  obtain ⟨hs,hc,he,_⟩ := (mem_parameters w _).mp h
  apply special i
  rw [← eq]
  exact (member hs hc he).1.1

theorem enumeration (w : ℕ) : fixedAt w =
    ↑(((indices w).image point) ∪ ((parametersAt w).image regularNumber)) := by
  ext n
  constructor
  · rintro ⟨hn,fx,len⟩
    apply Finset.mem_union.mpr
    by_cases reg : regular 10 n
    · right
      obtain ⟨s,c,e,hs,hc,he,rfl⟩ := (all_fixed n).mp ⟨reg,fx⟩
      exact Finset.mem_image.mpr ⟨(s,c,e),(mem_parameters w _).mpr
        ⟨hs,hc,he,(ElevenFixedInteger.width hs hc he).symm.trans len⟩,rfl⟩
    · left
      have sw : n ∈ atWidth w := ⟨⟨hn,fx,reg⟩,len⟩
      rwa [ElevenAllFixed.enumeration] at sw
  · intro h
    rcases Finset.mem_union.mp h with si|ri
    · have sw : n ∈ atWidth w := by rwa [ElevenAllFixed.enumeration]
      exact ⟨sw.1.1,sw.1.2.1,sw.2⟩
    · obtain ⟨⟨s,c,e⟩,mem,rfl⟩ := Finset.mem_image.mp ri
      obtain ⟨hs,hc,he,sz⟩ := (mem_parameters w _).mp mem
      have wd := ElevenFixedInteger.width hs hc he
      have pos : 0 < number11 s c e := by
        by_contra! bad
        have eq : number11 s c e=0 := by omega
        rw [eq] at wd
        simp at wd
        omega
      exact ⟨pos,(member hs hc he).2.2,wd.trans sz⟩

theorem total (w : ℕ) : (fixedAt w).ncard =
    (if w=2 then 1 else 0)+(if 8 ≤ w ∧ 4 ∣ w then 1 else 0)+
    (if 0 < w ∧ 9 ∣ w then 1 else 0)+(parametersAt w).card := by
  have sc := ElevenAllFixed.count w
  rw [ElevenAllFixed.enumeration,Set.ncard_coe_finset] at sc
  rw [enumeration,Set.ncard_coe_finset,Finset.card_union_of_disjoint (separation w),
    Finset.card_image_of_injOn (regular_inj w),sc]

/-- The two disjoint arithmetic progressions of regular parameter widths. -/
theorem split_width (s c e : ℕ) :
    (c ≤ e ∧ regularWidthOf (s,c,e)=2*s+15*c+4*(e-c)) ∨
    (e < c ∧ regularWidthOf (s,c,e)=2*s+15*e+9*(c-e)) := by
  by_cases h : c ≤ e
  · left
    simp only [regularWidthOf,min_eq_left h]
    omega
  · right
    simp only [regularWidthOf,min_eq_right (by omega : e ≤ c)]
    omega

end ElevenFixedCount
