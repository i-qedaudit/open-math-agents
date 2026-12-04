import TripleFixedView

/-! At a regular fixed point the multiplicity of digit one detects the end of the lower row. -/
namespace OddFixedEdges
open LiftCore LiftBags OddCutRows DyadicFixedRank TripleFixedBand
open KaprekarDigits OddFixedConsequences DyadicFixedNatural TripleFixedView

private theorem ordered {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    (low m a c).Pairwise (· ≤ ·) ∧ (lag a c).Pairwise (· ≤ ·) := by
  have sm {j : ℤ} (h : j∈asc a) := small j ((Multiset.mem_sort _).mp h)
  exact ⟨List.pairwise_append.mpr ⟨asc_order a,List.pairwise_replicate_of_refl,
    fun _ h _ e => (List.eq_of_mem_replicate e) ▸ (sm h).2.le⟩,
    List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl,asc_order a,
    fun _ e _ h => by have := List.eq_of_mem_replicate e; have := sm h; omega⟩⟩

theorem edges {m : ℤ} (hm : 2 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    (sums m a c).count 1=min c (a.count 1) ∧
    (sums m a c).count (2*m-1)=min c (a.count (m-1)) := by
  have absent (i : ℤ) (hi : i < 1) : upto i (asc a)=0 :=
    List.countP_eq_zero.mpr (fun j hj => by
      have := (small j ((Multiset.mem_sort _).mp hj)).1
      simp only [decide_eq_true_eq]; omega)
  have full (i : ℤ) (hi : m-1 ≤ i) : upto i (asc a)=(asc a).length :=
    List.countP_eq_length.mpr (fun j hj => by
      have := (small j ((Multiset.mem_sort _).mp hj)).2
      simp only [decide_eq_true_eq]; omega)
  have ct (t : ℤ) : upto (t-1) (asc a)+a.count t=upto t (asc a) := by
    have h := count_at (asc a) t
    rw [← Multiset.coe_count t (asc a)] at h
    change _+(bag (asc a)).count t=_ at h
    simpa only [bag_asc] using h
  have lowrank (i : ℤ) : upto i (low m a c)=upto i (asc a)+(if m ≤ i then c else 0) := by
    simp [upto,low,List.countP_replicate]
  have shiftrank (i : ℤ) : upto i (lag a c)=(if 0 ≤ i then c else 0)+upto i (asc a) := by
    simp [upto,lag,List.countP_replicate]
  obtain ⟨lo,sh⟩ := ordered small c
  have start := (row_band lo sh 1 0).1
  have finish := (row_band lo sh m (m-1)).1
  simp only [lowrank,shiftrank] at start finish
  have h1 := ct 1
  have h2 := ct (m-1)
  have z := absent 0 (by decide)
  have zm := absent (-1) (by decide)
  have mid := full (m-1) le_rfl
  have last := full m (by omega)
  change (List.zipWith (· + ·) (low m a c) (lag a c)).count 1=_ ∧
    (List.zipWith (· + ·) (low m a c) (lag a c)).count (2*m-1)=_
  rw [show m+(m-1)=2*m-1 by ring] at finish
  norm_num at h1 start
  simp only [if_neg (by omega : ¬ m ≤ 0),if_neg (by omega : ¬ m ≤ 1),add_zero] at start
  simp only [if_neg (by omega : ¬ m ≤ m-1),if_pos (le_refl m),if_pos (by omega : 0 ≤ m-1),
    if_pos (by omega : 0 ≤ m-1-1),add_zero] at finish
  omega

theorem first_digit {m n : ℕ} (hm : 2 ≤ m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) :
    let k := count (2*m) n
    let c := excess (2*m) n
    k 1=c+min c (k (m-1)) ∧ c < k 1 := by
  let k := count (2*m) n
  let c := excess (2*m) n
  obtain ⟨a,small,low,fold⟩ := rows (by omega) reg fix
  have edge := edges (m:=(m:ℤ)) (by omega) small c
  have start := low 1 (by decide) (by omega)
  have finish := low (m-1) (by omega) (by omega)
  have sum := fold 1 (by decide) (by omega)
  change k 1= _ at sum start
  change k (m-1)=_ at finish
  change k 1=c+min c (k (m-1)) ∧ c < k 1
  push_cast at sum start
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at finish
  rw [edge.1,edge.2,← start,← finish] at sum
  have tail : 0 < k (m-1) := reg.1 _ (by omega) (by omega)
  have hc : 0 < c := by
    have h := reg.2
    dsimp [c,excess,count] at *
    omega
  omega

end OddFixedEdges
