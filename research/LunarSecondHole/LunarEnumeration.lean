import LunarAlphabet

/-! Finite lists of token words and the exact coefficients of their generating series. -/
namespace LunarEnumeration
open LunarAlphabet LunarKernels LunarRenewal LunarLocalLimit Polynomial
noncomputable section

def join (a b : List (List ℕ)) := a.flatMap (fun s => b.map (s++·))

def bounded (a : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => [] :: join a (bounded a n)

theorem mem_join {a b : List (List ℕ)} {w : List ℕ} :
    w∈join a b ↔ ∃ s∈a, ∃ t∈b,s++t=w := by simp [join]

theorem mem_bounded (a : List (List ℕ)) (n : ℕ) (w : List ℕ) :
    w∈bounded a n ↔ ∃ ts : List (List ℕ), ts.length ≤ n ∧ (∀ t∈ts,t∈a) ∧ ts.flatten=w := by
  induction n generalizing w with
  | zero =>
    simp only [bounded,List.mem_singleton,Nat.le_zero,List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[],rfl,by simp,rfl⟩
    · rintro ⟨_,rfl,_,rfl⟩; rfl
  | succ n ih =>
    rw [bounded,List.mem_cons,mem_join]
    constructor
    · rintro (rfl|⟨s,hs,t,ht,rfl⟩)
      · exact ⟨[],by simp,by simp,rfl⟩
      · obtain ⟨ts,len,ok,rfl⟩ := (ih t).mp ht
        exact ⟨s::ts,by simpa using len,by simpa only [List.forall_mem_cons] using And.intro hs ok,rfl⟩
    · rintro ⟨ts,len,ok,rfl⟩
      cases ts with
      | nil => exact Or.inl rfl
      | cons s ts =>
        have h := (ih ts.flatten).mpr ⟨ts,by simpa using len,fun t ht => ok t (List.mem_cons_of_mem _ ht),rfl⟩
        exact Or.inr ⟨s,ok s (by simp),ts.flatten,h,rfl⟩

theorem weight_prefix {R : Type*} [CommRing R] (s : List ℕ) (b : List (List ℕ)) (z : R) :
    weights (b.map (s++·)) z=z^s.sum*weights b z := by
  induction b with
  | nil => simp [weights]
  | cons t b ih =>
    change z^(s++t).sum+weights (b.map (s++·)) z=z^s.sum*(z^t.sum+weights b z)
    rw [List.sum_append,pow_add,ih,mul_add]

theorem weight_join {R : Type*} [CommRing R] (a b : List (List ℕ)) (z : R) :
    weights (join a b) z=weights a z*weights b z := by
  induction a with
  | nil => simp [join,weights]
  | cons s a ih =>
    change weights (b.map (s++·)++join a b) z=(z^s.sum+weights a z)*weights b z
    rw [show ∀ x y : List (List ℕ), weights (x++y) z=weights x z+weights y z by simp [weights],
      weight_prefix,ih,add_mul]

theorem weight_count (a : List (List ℕ)) (n : ℕ) :
    (weights a Z).coeff n=((a.filter (fun w => w.sum==n)).length:ℝ)*delta n := by
  induction a with
  | nil => simp [weights]
  | cons s a ih =>
    change (Z^s.sum+weights a Z).coeff n=_
    rw [Polynomial.coeff_add,ih]
    simp only [Z,mul_pow,← map_pow,coeff_C_mul,coeff_X_pow]
    by_cases eq : s.sum=n
    · simp [eq,delta,add_mul,add_comm]
    · simp [eq,Ne.symm eq]

theorem complement (a : List (List ℕ)) (n : ℕ) (z : (weights a Z).coeff 0=0) :
    let t := weights a Z
    kernel t=(weights (bounded a n) Z:Poly)+(t:Series)^(n+1)*kernel t := by
  let t := weights a Z
  change kernel t=((weights (bounded a n) Z:Poly):Series)+(t:Series)^(n+1)*kernel t
  have fix := identity t z
  induction n with
  | zero =>
    have nil : weights (bounded a 0) Z=(1:Poly) := by simp [bounded,weights]
    rw [nil,Polynomial.coe_one,pow_one]
    linear_combination fix
  | succ n ih =>
    have h : weights (bounded a (n+1)) Z=1+t*weights (bounded a n) Z := by
      change Z^([].sum)+weights (join a (bounded a n)) Z=_
      rw [weight_join]; simp [t]
    rw [h,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,pow_succ (t:Series) (n+1)]
    linear_combination fix+(t:Series)*ih

theorem high {t : Poly} (z : t.coeff 0=0) (n : ℕ) (f : Series) :
    ((t:Series)^(n+1)*f).coeff n=0 := by
  have dvd : PowerSeries.X ∣ (t:Series) := PowerSeries.X_dvd_iff.mpr (by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe] using z)
  obtain ⟨s,eq⟩ := dvd
  rw [eq,mul_pow,mul_assoc,PowerSeries.coeff_X_pow_mul',if_neg (by omega)]

theorem bounded_count (a : List (List ℕ)) (n : ℕ) (z : (weights a Z).coeff 0=0) :
    (kernel (weights a Z)).coeff n=(((bounded a n).filter (fun w => w.sum==n)).length:ℝ)*delta n := by
  have h := congrArg (fun f : Series => f.coeff n) (complement a n z)
  simpa only [map_add,Polynomial.coeff_coe,high z,add_zero,weight_count] using h

end
end LunarEnumeration
