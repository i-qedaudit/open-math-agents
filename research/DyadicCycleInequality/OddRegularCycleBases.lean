import DyadicExcessCycle
import SmallBaseCycleInequality
import SeventeenCycleWitness
import NineResults

/-! The exact odd bases in which every regular cycle member has unequal disjoint cumulative digit counts. -/
namespace OddRegularCycleBases
open KaprekarDigits LiftCore LiftBags LiftRegular OddFixedFrame OddFixedConsequences RegularCycleCore
open KaprekarCoreCuts TwoPeriodicCycles

theorem primitive_regular {B n : ℕ} (hb : 0<B) (prim : primitiveProper (B+1) n) : regular B n := by
  obtain ⟨x,bd,proper,frame⟩ := prim
  simp only [Nat.add_sub_cancel] at bd proper frame
  change hist B n=({0}:Bag)+x+{(B:ℤ)} at frame
  have absent : (0:ℤ)∉x := fun m => by have := (bd _ ((Multiset.mem_sort _).mpr m)).1; omega
  have z := Multiset.count_eq_zero_of_notMem absent
  have top := proper.1 B hb le_rfl
  constructor
  · intro j lo hi
    by_cases zero : j=0
    · subst j
      rw [frame]
      simp
    · have pos := proper.1 j.toNat (by omega) (by omega)
      rw [Int.toNat_of_nonneg lo] at pos
      rw [frame,Multiset.count_add,Multiset.count_add]
      omega
  · rw [frame]
    simp only [Multiset.count_add,Multiset.count_singleton_self,Multiset.count_singleton,z]
    split_ifs <;> omega

theorem rotate {B k n : ℕ} (hb : 0<B) (pos : 0<k)
    (ret : Function.IsPeriodicPt (step (B+1)) k n) (proper : ∀ i, primitiveProper (B+1) ((step (B+1))^[i] n))
    (r : ℕ) : RegularCycle B ((step (B+1))^[r] n) := by
  refine ⟨⟨k,pos,ret.apply_iterate r⟩,?_⟩
  intro i
  rw [←Function.iterate_add_apply]
  exact primitive_regular hb (proper _)

private theorem regular_of_period {B k n : ℕ} (hb : 0<B) (pos : 0<k)
    (period : Function.minimalPeriod (step (B+1)) n=k) (proper : ∀ i, primitiveProper (B+1) ((step (B+1))^[i] n)) :
    RegularCycle B n := by
  have ret := Function.isPeriodicPt_minimalPeriod (step (B+1)) n
  rw [period] at ret
  exact rotate hb pos ret proper 0

/-- A counterexample at a genuinely periodic member, with every iterate primitive proper. -/
theorem dyadic_counter {v : ℕ} (hv : 5≤v) :
    ∃ n : ℕ, (∀ i : ℕ, primitiveProper (2^v+1) ((step (2^v+1))^[i] n)) ∧
      1<Function.minimalPeriod (step (2^v+1)) n ∧ ¬ FixedCounter.inequality (2^v+1) n := by
  obtain ⟨n,cycle,phases,_⟩ := DyadicExcessCycle.family hv
  let j := 2*v-1
  have ret := Function.isPeriodicPt_minimalPeriod (step (2^v+1)) n
  rw [cycle.2.2.1] at ret
  refine ⟨(step (2^v+1))^[j] n,?_,?_,?_⟩
  · intro i
    rw [←Function.iterate_add_apply]
    exact cycle.2.2.2 _
  · rw [Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts (by omega) ret),cycle.2.2.1]
    omega
  · have hit := phases j
    rw [Nat.mod_eq_of_lt (by dsimp [j]; omega),if_pos rfl] at hit
    intro all
    exact Finset.singleton_ne_empty _ (hit.symm.trans ((empty_iff _ _).2 all))

theorem nontrivial_counter {b : ℕ} (large : 7≤b) (odd : Odd b) :
    ∃ n : ℕ, (∀ i : ℕ, primitiveProper b ((step b)^[i] n)) ∧
      1<Function.minimalPeriod (step b) n ∧ ¬ FixedCounter.inequality b n := by
  obtain ⟨v,t,_,ht,base,_⟩ := every_odd (by omega) odd
  by_cases one : t=1
  · rw [one,Nat.mul_one] at base
    subst b
    by_cases low : v≤3
    · interval_cases v
      · norm_num at large
      · norm_num at large
      · obtain ⟨_,period,proper,fail,_⟩ := NineResults.explicit35
        exact ⟨_,proper,by change 1<Function.minimalPeriod (step 9) NineLiteral.n35; omega,fail⟩
      · have prim := SeventeenCycleWitness.cycle.1
        exact ⟨_,prim.2.2.2,by change 1<Function.minimalPeriod (step 17) SeventeenCycleWitness.witness; rw [prim.2.2.1]; decide,SeventeenCycleWitness.violates⟩
    · exact dyadic_counter (by omega)
  · have eq : b=t*2^(v+1)+1 := by rw [base,Nat.mul_comm]
    obtain ⟨n,_,_,period,phases⟩ := PeriodicCumulativeCuts.every_period (k:=v+2) (by omega) ht eq (by omega)
    exact ⟨n,fun i => (phases i).1,by omega,fun ok => one ((phases 0).2.2.2.mp ok)⟩

theorem odd_bases {b : ℕ} (hb : 3≤b) (odd : Odd b) :
    (∀ n : ℕ, RegularCycle (b-1) n → FixedCounter.inequality b n) ↔ b=3 ∨ b=5 := by
  constructor
  · intro all
    by_contra! outside
    have big : 7≤b := by obtain ⟨q,e⟩ := odd; omega
    obtain ⟨n,proper,period,fail⟩ := nontrivial_counter big odd
    apply fail (all n ?_)
    have adjust : b-1+1=b := by omega
    apply regular_of_period (k:=Function.minimalPeriod (step b) n) (by omega) (by omega)
    · rw [adjust]
    · rwa [adjust]
  · rintro (rfl|rfl) n h
    · exact SmallBaseCycleInequality.small (Or.inl rfl) h
    · exact SmallBaseCycleInequality.small (Or.inr rfl) h

theorem one_mod_four {b : ℕ} (hb : 3≤b) (residue : b%4=1) :
    (∀ n : ℕ, RegularCycle (b-1) n → FixedCounter.inequality b n) ↔ b=5 := by
  have odd : Odd b := ⟨b/2,by omega⟩
  rw [odd_bases hb odd]
  omega

end OddRegularCycleBases
