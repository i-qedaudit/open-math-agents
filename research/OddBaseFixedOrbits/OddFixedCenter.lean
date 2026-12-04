import OddFixedPairs

/-! The middle digit of a symmetric fixed core in every odd base. -/
namespace OddFixedCenter
open KaprekarDigits KaprekarWidth LiftCore LiftBags OddFixedPairs

theorem center {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m)
    {w c : ℕ} (wp : 0 < w) (bd : bounded (2*m) (asc (halves m a w c)))
    (fix : advance (2*m) (halves m a w c)=halves m a w c) : w=2*c := by
  let x := halves m a w c
  let b := a.map (fun d => 2*m-d)
  have large (d : ℤ) (h : d∈b) : m < d ∧ d < 2*m := by
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    have := small j hj
    omega
  have noL : 2*m∉a := by
    intro h; have := (small _ h).2; omega
  have noR : 2*m∉b := fun h => lt_irrefl _ (large _ h).2
  have maxCount : x.count (2*m)=c := by
    change (a+w • {m}+b+c • {2*m}).count (2*m)=c
    simp [Multiset.count_nsmul,Multiset.count_eq_zero_of_notMem noL,
      Multiset.count_eq_zero_of_notMem noR,show 2*m≠m by omega]
  obtain ⟨g,z,peel⟩ := peel_sorted (asc x) (asc_order x)
  have cz : c=z := maxCount.symm.trans (maximum (by omega) peel bd fix)
  have cut := peel.middle_le_cut (asc_order x) (m+1)
  rw [imbalance hm small w c,←cz] at cut
  have room : 2*c ≤ w := by
    by_cases h : (0:ℤ) ≤ c-w
    · rw [abs_of_nonneg h] at cut; omega
    · rw [abs_of_neg (by omega)] at cut; omega
  let l := asc a ++ List.replicate c m
  let r := asc b ++ List.replicate c (2*m)
  have lr : l.length=r.reverse.length := by simp [l,r,b,asc,Nat.add_comm]
  have lb : ∀ j∈l, j ≤ m := by
    intro j hj
    rcases List.mem_append.mp hj with ha|hm'
    · exact (small _ ((Multiset.mem_sort _).mp ha)).2.le
    · exact (List.eq_of_mem_replicate hm').le
  have rb : ∀ j∈r, m < j := by
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact (large _ ((Multiset.mem_sort _).mp h)).1
    · have := List.eq_of_mem_replicate h; omega
  have ordL : l.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨asc_order a,List.pairwise_replicate_of_refl,
    fun i hi j hj => (List.eq_of_mem_replicate hj) ▸ (small _ ((Multiset.mem_sort _).mp hi)).2.le⟩
  have ordR : r.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨asc_order b,List.pairwise_replicate_of_refl,
    fun i hi j hj => (List.eq_of_mem_replicate hj) ▸ (large _ ((Multiset.mem_sort _).mp hi)).2.le⟩
  let mid := List.replicate (w-c) m
  have ordM : (l++mid).Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨ordL,List.pairwise_replicate_of_refl,
    fun i hi j hj => (List.eq_of_mem_replicate hj) ▸ lb i hi⟩
  have order : (l++mid++r).Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨ordM,ordR,?_⟩
    intro i hi j hj
    have right := rb j hj
    rcases List.mem_append.mp hi with h|h
    · exact (lb i h).trans right.le
    · have := List.eq_of_mem_replicate h; omega
  have same : bag (l++mid++r)=x := by
    change bag (l++mid++r)=a+w • {m}+b+c • {2*m}
    simp only [l,r,mid,bag_append,bag_replicate,bag_asc]
    rw [add_assoc a (c • {m}),← add_nsmul,show c+(w-c)=w by omega]
    ac_rfl
  have rows := rows_peel m (w-c) (lo:=l) (hi:=r.reverse) lr lb (fun j h => rb j (List.mem_reverse.mp h))
  rw [List.reverse_reverse,← ordered_repr order same] at rows
  have out := maximum (by omega) rows bd fix
  rw [maxCount] at out
  omega

end OddFixedCenter
