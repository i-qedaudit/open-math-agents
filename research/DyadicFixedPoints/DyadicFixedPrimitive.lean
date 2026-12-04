import DyadicFixedClassification

/-! The uniqueness question for primitive proper fixed points in all odd bases. -/
namespace DyadicFixedPrimitive
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences
open DyadicFixedNatural DyadicFixedClassification FixedSubgroup OddFixedOrbits

def points (b : ℕ) := {n : ℕ | step b n=n ∧ primitiveProper b n}

theorem primitive_iff (v n : ℕ) :
    n∈points (2^(v+1)+1) ↔ n=point v 1 1 := by
  let B := 2^(v+1)
  have bp : 0 < B := by dsimp [B]; positivity
  constructor
  · rintro ⟨fix,x,bd,proper,hh⟩
    change bounded B (asc x) at bd
    change properCore B x at proper
    change hist B n={0}+x+{(B:ℤ)} at hh
    have zero : x.count 0=0 := Multiset.count_eq_zero_of_notMem (fun h => by
      have bd0 := bd 0 ((Multiset.mem_sort _).mpr h)
      omega)
    have z : count B n 0=1 := by simp [count,hh,zero,show (0:ℤ)≠(B:ℤ) by omega]
    have top : count B n B=x.count (B:ℤ)+1 := by simp [count,hh,bp.ne']
    have inner (j : ℕ) (jp : 0 < j) (jb : j < B) : count B n j=x.count (j:ℤ) := by
      simp only [count,hh,Multiset.count_add,Multiset.count_singleton,if_neg (by omega : (j:ℤ)≠0),
        if_neg (by omega : (j:ℤ)≠(B:ℤ)),zero_add,add_zero]
    have cp := proper.1 B bp le_rfl
    have reg : regular B n := by
      refine ⟨?_,?_⟩
      · intro j jl jb
        by_cases zz : j=0
        · subst j; change 0 < count B n 0; omega
        · by_cases jt : j=(B:ℤ)
          · subst j; change 0 < count B n B; omega
          · have jn : (j.toNat:ℤ)=j := Int.toNat_of_nonneg jl
            have ne := inner j.toNat (by omega) (by omega)
            have hit := proper.1 j.toNat (by omega) (by omega)
            simpa only [count,jn] using (show 0 < count B n j.toNat by omega)
      · change count B n 0 < count B n B
        omega
    have ex : excess B n=x.count (B:ℤ) := by unfold excess; rw [z,top]; omega
    have one := proper.2 (x.count (B:ℤ)) (by
      intro j jp jb
      by_cases jt : j=B
      · subst j; exact dvd_rfl
      · have eq := dyadic_digit (v:=v) (n:=n) (j:=j) reg fix jp (by change j < B; omega)
        change count B n j=2*excess B n at eq
        rw [inner j jp (by omega),ex] at eq
        simp [eq])
    exact (classify v (by decide : 0<1) (by decide : 0<1)).mp ⟨⟨reg,z,by change count B n B=1+1; omega⟩,fix⟩
  · rintro rfl
    obtain ⟨idx,fix⟩ := (classify v (by decide : 0<1) (by decide : 0<1)).mpr rfl
    exact ⟨fix,unit_primitive bp ⟨idx.1,by simpa [count] using idx.2.1,idx.2.2⟩⟩

theorem dyadic_unique (v : ℕ) : ∃! n : ℕ, n∈points (2^(v+1)+1) :=
  ⟨point v 1 1,(primitive_iff v _).mpr rfl,fun n h => (primitive_iff v n).mp h⟩

/-- Independent orbit weights already give infinitely many primitive proper points when t>1. -/
theorem mixed_infinite (v : ℕ) {t : ℕ} (ht : 1 < t) (odd : Odd t) :
    (points (2^(v+1)*t+1)).Infinite := by
  let a := 2^(v+1)
  have ap : 0 < a := by dsimp [a]; positivity
  have tp : 0 < t := by omega
  let q := fun u : ℕ => weighted a t (fun _ => u)
  have ok (u : ℕ) : OddFixedDecompose.allowed a t (q u) :=
    (weights_allowed ap tp odd _).mpr (fun _ _ => ⟨rfl,rfl⟩)
  let f := fun u : ℕ => OddFixedClassification.integer a t 1 1 (q u)
  have injection : Function.Injective f := by
    intro u w eq
    have both := OddFixedClassification.parameter_injective tp odd (by decide : 0<1) (by decide : 0<1) (ok u) (ok w) eq
    have hit : (a:ℤ)∈multiples a t := (multiples_mem tp _).mpr ⟨1,by omega,by ring⟩
    have same := congrArg (Multiset.count (a:ℤ)) both
    simpa [q,weight_count ap,hit] using same
  apply Set.infinite_of_injective_forall_mem injection
  intro u
  obtain ⟨data,fix⟩ := (OddFixedClassification.realize_parameter tp odd (by decide : 0<1) (by decide : 0<1) (ok u)).2
  have idx := indexed (by decide : 0<1) (by decide : 0<1) data
  exact ⟨fix,unit_primitive (Nat.mul_pos ap tp) ⟨idx.1,by simpa [count] using idx.2.1,idx.2.2⟩⟩

theorem dichotomy {b : ℕ} (hb : 3 ≤ b) (odd : Odd b) :
    ((∃! n : ℕ, n∈points b) ↔ ∃ v : ℕ, b=2^(v+1)+1) ∧
    ((¬∃ v : ℕ, b=2^(v+1)+1) → (points b).Infinite) := by
  obtain ⟨m,hm⟩ := odd
  obtain ⟨v,t,ot,fac⟩ := Nat.exists_eq_two_pow_mul_odd (n:=m) (by omega)
  have form : b=2^(v+1)*t+1 := by rw [hm,fac,pow_succ']; ring
  have tp : 0 < t := by obtain ⟨q,hq⟩ := ot; omega
  have many (h : ¬∃ v : ℕ, b=2^(v+1)+1) : (points b).Infinite := by
    have nt : t≠1 := by rintro rfl; exact h ⟨v,by simpa using form⟩
    rw [form]
    exact mixed_infinite v (by omega) ot
  refine ⟨⟨?_,?_⟩,many⟩
  · rintro ⟨n,_,one⟩
    by_contra no
    apply many no
    exact (Set.finite_singleton n).subset (fun m hm => Set.mem_singleton_iff.mpr (one m hm))
  · rintro ⟨u,rfl⟩
    exact dyadic_unique u

end DyadicFixedPrimitive
