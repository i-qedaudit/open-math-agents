import TwentySevenFixedInteger

/-! Primitivity and an unbounded family satisfying the cumulative inequality in base 27. -/
namespace TwentySevenPrimitive
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences
open DyadicFixedNatural TwentyOneFixedInequality TwentySevenInequality TwentySevenFixedRegion

theorem core_iff {c p q : ℕ} (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    properCore 26 (core c p q) ↔ Nat.gcd (Nat.gcd c p) q=1 := by
  constructor
  · intro h
    let g := Nat.gcd (Nat.gcd c p) q
    apply h.2 g
    intro j lo hi
    rw [core_digit c p q j hi]
    have dc : g ∣ c := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left c p)
    have dp : g ∣ p := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right c p)
    have dq : g ∣ q := Nat.gcd_dvd_right _ _
    have twice := dvd_mul_of_dvd_right dc 2
    have raised := dvd_add dc dq
    have diff := Nat.dvd_sub raised dp
    have cp := Nat.dvd_sub dc dp
    have cq := Nat.dvd_sub dc dq
    have tp := Nat.dvd_sub twice dp
    have tq := Nat.dvd_sub twice dq
    have tpq := Nat.dvd_sub tp dq
    interval_cases j <;> simp only [copies] <;> assumption
  · intro gcd
    constructor
    · intro j lo hi
      rw [core_digit c p q j hi]
      interval_cases j <;> simp only [copies] <;> omega
    · intro d common
      have top := common 26 (by decide) (by decide)
      have four := common 4 (by decide) (by decide)
      have eight := common 8 (by decide) (by decide)
      rw [core_digit _ _ _ 26 (by decide)] at top
      rw [core_digit _ _ _ 4 (by decide)] at four
      rw [core_digit _ _ _ 8 (by decide)] at eight
      change d ∣ c at top
      change d ∣ c-p at four
      change d ∣ c-q at eight
      have dp := Nat.dvd_sub top four
      have dq := Nat.dvd_sub top eight
      rw [show c-(c-p)=p by omega] at dp
      rw [show c-(c-q)=q by omega] at dq
      exact Nat.eq_one_of_dvd_one (gcd ▸ Nat.dvd_gcd (Nat.dvd_gcd top dp) dq)

theorem primitive_iff {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    primitiveProper 27 (number27 s c p q) ↔ s=1 ∧ Nat.gcd (Nat.gcd c p) q=1 := by
  have form := (realize hs hp pq bound).2.1
  constructor
  · rintro ⟨y,bd,proper,h⟩
    change bounded 26 (asc y) at bd
    change properCore 26 y at proper
    change hist 26 (number27 s c p q)={0}+y+{(26:ℤ)} at h
    have absent : y.count 0=0 := Multiset.count_eq_zero_of_notMem (fun z => by
      have := bd 0 ((Multiset.mem_sort _).mpr z); omega)
    have zeros := (member hs hp pq bound).1.2.1
    change (hist 26 (number27 s c p q)).count 0=s at zeros
    rw [h] at zeros
    have one : s=1 := by simpa [absent] using zeros.symm
    refine ⟨one,?_⟩
    rw [form,one] at h
    have both : ({0}:Bag)+core c p q+{(26:ℤ)}={0}+y+{(26:ℤ)} := by simpa [outer] using h
    have same : core c p q=y := add_left_cancel (add_right_cancel both)
    apply (core_iff hp pq bound).mp
    rwa [same]
  · rintro ⟨rfl,gcd⟩
    exact ⟨core c p q,(prepared hp pq bound).1,(core_iff hp pq bound).mpr gcd,by simpa [outer] using form⟩

theorem infinite_family {c : ℕ} (hc : 4 ≤ c) :
    let n := number27 1 c 1 2
    primitiveProper 27 n ∧ regular 26 n ∧ step 27 n=n ∧
      inequality 26 (count 26 n) ∧ count 26 n 4<c ∧ count 26 n 8<c ∧
      (Nat.digits 27 n).length=39*c-4 := by
  have b : 1+2 ≤ c := by omega
  have positive : 0 < (1:ℕ) := by decide
  have pq : 1 ≤ (2:ℕ) := by decide
  have mem := member positive positive pq b
  have inside := member_region positive positive pq b
  dsimp only
  refine ⟨(primitive_iff positive positive pq b).mpr ⟨rfl,by simp⟩,mem.1.1,mem.2,
    (passing positive positive pq b).mpr ⟨by decide,by omega⟩,inside.1,inside.2.1,?_⟩
  rw [TwentySevenInequality.width positive positive pq b]
  omega

end TwentySevenPrimitive
