import TripleFixedCoverage

/-! Three parameters for the ordinary fixed integers in bases with maximum digit three times a power of two. -/
namespace TripleFixedFamily
open KaprekarDigits LiftCore LiftBags LiftFamily FixedSubgroup OddFixedOrbits OddFixedDecompose
open OddFixedFrame OddFixedConsequences DyadicFixedNatural DyadicFixedClassification TripleFixedCoverage

def scale (v : ℕ) := 2^(v+1)
def weight (a u : ℕ) := weighted a 3 (fun _ => u)
def value (v s c u : ℕ) := OddFixedClassification.integer (scale v) 3 s c (weight (scale v) u)

theorem membership (a : ℕ) (j : ℤ) : j∈multiples a 3 ↔ j=(a:ℤ) ∨ j=2*(a:ℤ) := by
  rw [multiples_mem (by decide : 0 < 3)]
  constructor
  · rintro ⟨d,⟨lo,hi⟩,rfl⟩
    interval_cases d <;> simp [mul_comm]
  · rintro (rfl|rfl)
    · exact ⟨1,by decide,by ring⟩
    · exact ⟨2,by decide,by ring⟩

theorem normalized {a : ℕ} (ha : 0 < a) (k : ℤ → ℕ) (ok : constantOnOrbits a 3 k) :
    weighted a 3 k=weight a (k (a:ℤ)) := by
  have mem := (membership a (a:ℤ)).mpr (Or.inl rfl)
  have ne : negDigit (a*3) (a:ℤ)=2*(a:ℤ) := by
    change rep ((a*3:ℕ):ℤ) (-(a:ℤ))=_
    rw [rep_neg (by push_cast; omega : 1 ≤ (a:ℤ) ∧ (a:ℤ) < ((a*3:ℕ):ℤ))]
    push_cast
    ring
  have same := (ok _ mem).1
  rw [ne] at same
  apply Multiset.ext.mpr
  intro j
  simp only [weight,weight_count ha]
  split_ifs with h
  · rcases (membership a j).mp h with rfl|rfl
    · rfl
    · exact same
  · rfl

theorem allowed_weight {a : ℕ} (ha : 0 < a) (u : ℕ) : allowed a 3 (weight a u) :=
  (weights_allowed ha (by decide) (by decide) _).mpr (fun _ _ => ⟨rfl,rfl⟩)

theorem weight_card (a u : ℕ) : (weight a u).card=2*u := by
  rw [weight,weighted,fill_const,bag_asc,Multiset.card_nsmul,multiples_card]
  omega

theorem member (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) (u : ℕ) :
    index (top v) s c (value v s c u) ∧ step (top v+1) (value v s c u)=value v s c u := by
  have ap : 0 < scale v := by dsimp [scale]; positivity
  have data := (OddFixedClassification.realize_parameter (by decide : 0 < 3) (by decide : Odd 3)
    hs hc (allowed_weight ap u)).2
  exact ⟨indexed hs hc data.1,data.2⟩

theorem digit (v : ℕ) {s c j : ℕ} (hs : 0 < s) (hc : 0 < c) (u : ℕ) (jp : 0 < j) (jb : j < top v) :
    count (top v) (value v s c u) j = if j=scale v ∨ j=2*scale v then c+u else 2*c := by
  let a := scale v
  have ap : 0 < a := by dsimp [a,scale]; positivity
  have hh := (OddFixedClassification.realize_parameter (by decide : 0 < 3) (by decide : Odd 3)
    hs hc (allowed_weight ap u)).1
  change hist (top v) (value v s c u)=outer (top v) s (OddFixedClassification.profile a 3 c (weight a u)) at hh
  have k := OddFixedClassification.interior_count ap (by decide : 0 < 3) c (fun _ => u) (d:=(j:ℤ))
    (by omega) (by exact_mod_cast jb)
  simp only [membership] at k
  change (hist (top v) (value v s c u)).count (j:ℤ)=_
  rw [hh]
  simp only [outer,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,if_neg (by omega : (j:ℤ)≠0),
    if_neg (by exact_mod_cast jb.ne : (j:ℤ)≠(top v:ℤ)),mul_zero,zero_add,add_zero]
  have cast : ((j:ℤ)=2*(a:ℤ)) ↔ j=2*a := by omega
  simpa [weight,a,show ((j:ℤ)=2*((scale v:ℕ):ℤ)) ↔ j=2*scale v from cast] using k

theorem injective (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) :
    Function.Injective (value v s c) := by
  intro u w eq
  have ap : 0 < scale v := by dsimp [scale]; positivity
  have ab : scale v < top v := by change scale v < scale v*3; omega
  have a := digit v hs hc u ap ab
  have b := digit v hs hc w ap ab
  rw [eq] at a
  simpa using a.symm.trans b

theorem classification (v : ℕ) {s c n : ℕ} (hs : 0 < s) (hc : 0 < c) :
    (index (top v) s c n ∧ step (top v+1) n=n) ↔ ∃! u : ℕ, n=value v s c u := by
  constructor
  · rintro ⟨idx,fix⟩
    have data := chamber v idx fix
    obtain ⟨k,ok,form⟩ := (OddFixedClassification.orbit_classification (v:=v)
      (by decide : 0 < 3) (by decide : Odd 3) hs hc n).mp ⟨data,fix⟩
    have ap : 0 < scale v := by dsimp [scale]; positivity
    change n=OddFixedClassification.integer (scale v) 3 s c (weighted (scale v) 3 k) at form
    rw [normalized ap k ok] at form
    refine ⟨k (scale v),form,?_⟩
    intro u same
    exact injective v hs hc (same.symm.trans form)
  · rintro ⟨u,rfl,_⟩
    exact member v hs hc u

theorem all_fixed (v n : ℕ) : (regular (top v) n ∧ step (top v+1) n=n) ↔
    ∃ s c u : ℕ, 0 < s ∧ 0 < c ∧ n=value v s c u := by
  constructor
  · rintro ⟨reg,fix⟩
    let s := count (top v) n 0
    let c := excess (top v) n
    have hs : 0 < s := reg.1 0 (by omega) (by omega)
    have lt : s < count (top v) n (top v) := reg.2
    have hc : 0 < c := by dsimp [c,excess,s] at *; omega
    have idx : index (top v) s c n := ⟨reg,rfl,by change count _ _ _=s+(count _ _ _-s); omega⟩
    obtain ⟨u,eq,_⟩ := (classification v hs hc).mp ⟨idx,fix⟩
    exact ⟨s,c,u,hs,hc,eq⟩
  · rintro ⟨s,c,u,hs,hc,rfl⟩
    have h := member v hs hc u
    exact ⟨h.1.1,h.2⟩

theorem width (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) (u : ℕ) :
    (Nat.digits (top v+1) (value v s c u)).length=2*s+c*(2*top v-3)+2*u := by
  have ap : 0 < scale v := by dsimp [scale]; positivity
  have w := OddFixedClassification.width (by decide : 0 < 3) (by decide : Odd 3) hs hc (allowed_weight ap u)
  simpa only [weight_card,top,value,scale] using w

end TripleFixedFamily
