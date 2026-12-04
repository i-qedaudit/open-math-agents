import TripleFixedFamily

/-! The common divisor of the reduced digit counts and the primitive proper members. -/
namespace TripleFixedPrimitive
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences
open DyadicFixedNatural TripleFixedCoverage TripleFixedFamily

def core (v c u : ℕ) := OddFixedClassification.profile (scale v) 3 c (weight (scale v) u)

theorem framed (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) (u : ℕ) :
    hist (top v) (value v s c u)=outer (top v) s (core v c u) :=
  (OddFixedClassification.realize_parameter (by decide : 0 < 3) (by decide : Odd 3) hs hc
    (allowed_weight (by dsimp [scale]; positivity : 0 < scale v) u)).1

theorem bounded_core (v : ℕ) {c : ℕ} (hc : 0 < c) (u : ℕ) : bounded (top v) (asc (core v c u)) :=
  (OddFixedClassification.core_data (by decide : 0 < 3) (by decide : Odd 3) hc
    (allowed_weight (by dsimp [scale]; positivity : 0 < scale v) u)).1.1

theorem core_count (v : ℕ) {c j : ℕ} (hc : 0 < c) (u : ℕ) (jp : 0 < j) (jb : j ≤ top v) :
    (core v c u).count (j:ℤ)=
      if j=top v then c else if j=scale v ∨ j=2*scale v then c+u else 2*c := by
  have base := (member v (by decide : 0 < 1) hc u).1.2.2
  have form := framed v (by decide : 0 < 1) hc u
  by_cases high : j=top v
  · subst j
    change (hist (top v) (value v 1 c u)).count ((top v:ℕ):ℤ)=1+c at base
    rw [form] at base
    simp only [outer,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,
      if_neg (by omega : ((top v:ℕ):ℤ)≠0),ite_true,mul_zero,mul_one,zero_add] at base
    simpa using (show (core v c u).count ((top v:ℕ):ℤ)=c by omega)
  · have vis := digit v (by decide : 0 < 1) hc u jp (lt_of_le_of_ne jb high)
    change (hist (top v) (value v 1 c u)).count (j:ℤ)=_ at vis
    rw [form] at vis
    simpa only [outer,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,
      if_neg (by omega : (j:ℤ)≠0),if_neg (by exact_mod_cast high : (j:ℤ)≠(top v:ℤ)),
      if_neg high,mul_zero,zero_add,add_zero] using vis

theorem core_proper (v : ℕ) {c : ℕ} (hc : 0 < c) (u : ℕ) :
    properCore (top v) (core v c u) ↔ Nat.Coprime c u := by
  have ap : 0 < scale v := by dsimp [scale]; positivity
  have ab : scale v < top v := by change scale v < scale v*3; omega
  constructor
  · intro h
    apply h.2 (Nat.gcd c u)
    intro j jp jb
    rw [core_count v hc u jp jb]
    have left := Nat.gcd_dvd_left c u
    have right := Nat.gcd_dvd_right c u
    split_ifs
    · exact left
    · exact dvd_add left right
    · exact dvd_mul_of_dvd_right left 2
  · intro cop
    constructor
    · intro j jp jb
      rw [core_count v hc u jp jb]
      split_ifs <;> omega
    · intro d common
      have x := common (top v) (by omega) le_rfl
      have y := common (scale v) ap ab.le
      rw [core_count v hc u (by omega) le_rfl,if_pos rfl] at x
      rw [core_count v hc u ap ab.le,if_neg ab.ne,if_pos (Or.inl rfl)] at y
      have du : d ∣ u := (Nat.dvd_add_iff_right x).mpr y
      exact Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd x du)

theorem primitive_value (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) (u : ℕ) :
    primitiveProper (top v+1) (value v s c u) ↔ s=1 ∧ Nat.Coprime c u := by
  have bp : 0 < top v := by dsimp [top]; positivity
  have form := framed v hs hc u
  constructor
  · rintro ⟨y,bd,proper,h⟩
    change bounded (top v) (asc y) at bd
    change properCore (top v) y at proper
    change hist (top v) (value v s c u)={0}+y+{((top v:ℕ):ℤ)} at h
    have abs0 : y.count 0=0 := Multiset.count_eq_zero_of_notMem (fun z => by
      have := bd 0 ((Multiset.mem_sort _).mpr z); omega)
    have zeros := (member v hs hc u).1.2.1
    change (hist (top v) (value v s c u)).count 0=s at zeros
    rw [h] at zeros
    have one : s=1 := by simpa [abs0,show (0:ℤ)≠(top v:ℤ) by omega] using zeros.symm
    refine ⟨one,?_⟩
    rw [form,one] at h
    have same : core v c u=y := by
      have both : ({0}:Bag)+core v c u+{((top v:ℕ):ℤ)}={0}+y+{((top v:ℕ):ℤ)} := by
        simpa only [outer,one_smul] using h
      exact add_left_cancel (add_right_cancel both)
    exact (core_proper v hc u).mp (by rw [same]; exact proper)
  · rintro ⟨rfl,cop⟩
    exact ⟨core v c u,bounded_core v hc u,(core_proper v hc u).mpr cop,by simpa [outer] using form⟩

theorem primitive_points (v n : ℕ) :
    (primitiveProper (top v+1) n ∧ step (top v+1) n=n) ↔
    ∃ c u : ℕ, 0 < c ∧ Nat.Coprime c u ∧ n=value v 1 c u := by
  constructor
  · rintro ⟨proper,fix⟩
    have reg : regular (top v) n := by
      obtain ⟨x,bd,h,eq⟩ := proper
      change bounded (top v) (asc x) at bd
      change properCore (top v) x at h
      change hist (top v) n={0}+x+{((top v:ℕ):ℤ)} at eq
      have bp : 0 < top v := by dsimp [top]; positivity
      have z : x.count 0=0 := Multiset.count_eq_zero_of_notMem (fun hit => by
        have := bd 0 ((Multiset.mem_sort _).mpr hit); omega)
      have mx := h.1 (top v) bp le_rfl
      refine ⟨?_,?_⟩
      · intro j lo hi
        by_cases a : j=0
        · subst j; simp [eq,z,show (0:ℤ)≠(top v:ℤ) by omega]
        · have p := h.1 j.toNat (by omega) (by omega)
          rw [Int.toNat_of_nonneg lo] at p
          rw [eq,Multiset.count_add,Multiset.count_add]
          omega
      · simp only [eq,Multiset.count_add,Multiset.count_singleton,z,
          if_neg (by omega : (0:ℤ)≠(top v:ℤ)),if_neg (by omega : (top v:ℤ)≠0)]
        omega
    obtain ⟨s,c,u,hs,hc,rfl⟩ := (all_fixed v n).mp ⟨reg,fix⟩
    obtain ⟨rfl,coprime⟩ := (primitive_value v hs hc u).mp proper
    exact ⟨c,u,hc,coprime,rfl⟩
  · rintro ⟨c,u,hc,cop,rfl⟩
    exact ⟨(primitive_value v (by decide) hc u).mpr ⟨rfl,cop⟩,(member v (by decide) hc u).2⟩

end TripleFixedPrimitive
