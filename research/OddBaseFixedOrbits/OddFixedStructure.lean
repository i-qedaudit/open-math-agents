import OddFixedCenter

/-! The reduced central multiplicity of an ordinary regular fixed point in any odd base. -/
namespace OddFixedStructure
open KaprekarDigits KaprekarWidth LiftCore LiftBags OddFixedPairs

private theorem rearrange (d e a mid other : Bag) : d+e+(a+mid+other)=(e+a)+mid+(d+other) := by ac_rfl

private theorem split_gaps {m : ℤ} {g : Word} (valid : ∀ d∈g, 1 ≤ d ∧ d < 2*m) :
    ∃ (a : Bag) (w : ℕ), (∀ j∈a, 1 ≤ j ∧ j < m) ∧
      bag g + (bag g).map (fun d => 2*m-d) = a + w • {m} + a.map (fun d => 2*m-d) := by
  induction g with
  | nil => exact ⟨0,0,by simp,by simp⟩
  | cons d g ih =>
    have range := valid d (by simp)
    obtain ⟨a,w,small,shape⟩ := ih (fun j hj => valid j (by simp [hj]))
    by_cases less : d < m
    · refine ⟨{d}+a,w,?_,?_⟩
      · intro j hj
        rcases Multiset.mem_add.mp hj with h|h
        · simpa only [Multiset.mem_singleton.mp h] using And.intro range.1 less
        · exact small j h
      · simp only [bag_cons,Multiset.map_add,Multiset.map_singleton]
        rw [show {d}+bag g+({2*m-d}+(bag g).map (fun j => 2*m-j))=
          {d}+{2*m-d}+(bag g+(bag g).map (fun j => 2*m-j)) by ac_rfl,shape]
        ac_rfl
    · by_cases eq : d=m
      · subst d
        refine ⟨a,w+2,small,?_⟩
        have reflected : 2*m-m=m := by ring
        simp only [bag_cons,Multiset.map_add,Multiset.map_singleton,add_nsmul,two_nsmul,reflected]
        rw [show {m}+bag g+({m}+(bag g).map (fun j => 2*m-j))=
          {m}+{m}+(bag g+(bag g).map (fun j => 2*m-j)) by ac_rfl,shape]
        ac_rfl
      · let e := 2*m-d
        have be : 1 ≤ e ∧ e < m := by dsimp [e]; omega
        refine ⟨{e}+a,w,?_,?_⟩
        · intro j hj
          rcases Multiset.mem_add.mp hj with h|h
          · exact (Multiset.mem_singleton.mp h) ▸ be
          · exact small j h
        · have reflected : 2*m-e=d := by dsimp [e]; ring
          simp only [bag_cons,Multiset.map_add,Multiset.map_singleton,reflected]
          change {d}+bag g+({e}+(bag g).map (fun j => 2*m-j))=_
          rw [show {d}+bag g+({e}+(bag g).map (fun j => 2*m-j))=
            {d}+{e}+(bag g+(bag g).map (fun j => 2*m-j)) by ac_rfl,shape]
          exact rearrange {d} {e} a _ _

theorem halves_of_fixed {m : ℤ} (hm : 1 ≤ m) {x : Bag} (bd : bounded (2*m) (asc x)) (fix : advance (2*m) x=x) :
    ∃ a : Bag, (∀ j∈a, 1 ≤ j ∧ j < m) ∧ x=halves m a (x.count m) (x.count (2*m)) := by
  obtain ⟨g,z,peel⟩ := peel_sorted (asc x) (asc_order x)
  have top := maximum (by omega) peel bd fix
  obtain ⟨a,w,small,eq⟩ := split_gaps (NineFixedCore.range_of_peel peel bd)
  have form : x=halves m a w z := by
    calc
      x = bag (reduced (2*m) (asc x)) := fix.symm
      _ = bag g+(bag g).map (fun d => 2*m-d)+z • {2*m} := by
        rw [reduced_peel (by omega) peel bd,bag_append,bag_append,bag_replicate,bag_map,
          show bag g.reverse=bag g from Multiset.coe_reverse _]
        ac_rfl
      _ = halves m a w z := by rw [eq]; rfl
  have miss : m∉a := fun h => lt_irrefl m (small _ h).2
  have other : m∉a.map (fun d => 2*m-d) := by
    intro h
    obtain ⟨d,hd,e⟩ := Multiset.mem_map.mp h
    have := (small _ hd).2
    omega
  have central : x.count m=w := by
    rw [form]
    simp [halves,Multiset.count_nsmul,Multiset.count_eq_zero_of_notMem miss,
      Multiset.count_eq_zero_of_notMem other,show m≠2*m by omega]
  exact ⟨a,small,by simpa only [central,top] using form⟩

theorem middle_count {m : ℤ} (hm : 1 ≤ m) {x : Bag} (bd : bounded (2*m) (asc x)) (fix : advance (2*m) x=x)
    (positive : 0 < x.count m) : x.count m=2*x.count (2*m) := by
  obtain ⟨a,small,shape⟩ := halves_of_fixed hm bd fix
  apply OddFixedCenter.center hm small positive
  · rwa [← shape]
  · rwa [← shape]

end OddFixedStructure
