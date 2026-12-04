import OddOrbitInequality

/-! An explicit list of all coincident disjoint prefix and suffix sums. -/
namespace OddOrbitTies
open LiftBags FixedSubgroup OddFixedDecompose OddFixedClassification DyadicFixedNatural
open OddFixedPrefix OddOrbitInequality

/-- Each positive multiple of a strictly below the midpoint supplies one candidate. -/
def slots (a t : ℕ) := (List.range ((t-1)/2)).map (fun j =>
  let i := a*(j+1)
  (i,a*t-(i-1)))

def ties (a t : ℕ) (q : Bag) := (slots a t).filter (fun p => decide ((p.1:ℤ)∉q))

theorem slots_mem {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (i u : ℕ) :
    (i,u)∈slots a t ↔ 0 < i ∧ 2*i < a*t ∧ u=a*t-(i-1) ∧ (i:ℤ)∈multiples a t := by
  simp only [slots,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,jb,eq⟩
    have first : a*(j+1)=i := congrArg Prod.fst eq
    have second : a*t-(a*(j+1)-1)=u := congrArg Prod.snd eq
    subst i
    have bound : 2*(j+1) < t := by omega
    refine ⟨Nat.mul_pos ha (by omega),?_,second.symm,?_⟩
    · rw [show 2*(a*(j+1))=a*(2*(j+1)) by ring]
      exact Nat.mul_lt_mul_of_pos_left bound ha
    · apply (multiples_mem ht _).mpr
      refine ⟨(j:ℤ)+1,⟨by omega,by omega⟩,?_⟩
      push_cast
      rfl
  · rintro ⟨ip,ib,rfl,hit⟩
    obtain ⟨j,hj,eq⟩ := (multiples_mem ht _).mp hit
    let v := j.toNat
    have vp : 0 < v := by dsimp [v]; omega
    have cast : (v:ℤ)=j := Int.toNat_of_nonneg (by omega)
    have prod : a*v=i := by exact_mod_cast (show (a:ℤ)*(v:ℤ)=(i:ℤ) by rwa [cast])
    have mult : a*(2*v) < a*t := by rwa [show a*(2*v)=2*(a*v) by ring,prod]
    have bound := Nat.lt_of_mul_lt_mul_left mult
    exact ⟨v-1,by omega,by simp [show v-1+1=v by omega,prod]⟩

theorem slots_nodup {a : ℕ} (ha : 0 < a) (t : ℕ) : (slots a t).Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro x _ y _ eq
  have h : a*(x+1)=a*(y+1) := congrArg Prod.fst eq
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ha h)

theorem all_ties {v t s c : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) (i u : ℕ) :
    let a := 2^(v+1)
    tie (a*t) (count (a*t) (integer a t s c q)) i u ↔ (i,u)∈ties a t q := by
  dsimp only
  have criterion := tie_parameter ht odd hs hc ok i u
  dsimp only at criterion
  rw [criterion]
  simp only [ties,List.mem_filter,decide_eq_true_eq,slots_mem (a:=2^(v+1)) (pow_pos (by decide) _) ht i u]
  tauto

theorem distinct {a : ℕ} (ha : 0 < a) (t : ℕ) (q : Bag) : (ties a t q).Nodup :=
  (slots_nodup ha t).filter _

theorem zero_count (a t : ℕ) : (ties a t 0).length=(t-1)/2 := by
  simp [ties,slots]

end OddOrbitTies
