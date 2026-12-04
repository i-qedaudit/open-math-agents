import OddFixedStructure

/-! An unrestricted regular fixed core is a sum of two increasing rows folded at the middle. -/
namespace OddCutRows
open KaprekarDigits KaprekarWidth LiftCore LiftBags OddFixedPairs

def low (m : ℤ) (a : Bag) (c : ℕ) := asc a ++ List.replicate c m
def lag (a : Bag) (c : ℕ) := List.replicate c (0:ℤ) ++ asc a
def sums (m : ℤ) (a : Bag) (c : ℕ) := List.zipWith (· + ·) (low m a c) (lag a c)

theorem core_step {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d ∈ a, 1 ≤ d ∧ d < m) (c : ℕ) :
    advance (2*m) (halves m a (2*c) c) = bag (sums m a c) +
      (bag (sums m a c)).map (fun d => 2*m-d) + c • {2*m} := by
  let lo := low m a c
  let sh := lag a c
  let neg := fun d : ℤ => 2*m-d
  let hi := sh.map neg
  let mid := List.replicate c m
  let src := lo++mid++hi.reverse
  have sm {d : ℤ} (h : d ∈ asc a) : 1 ≤ d ∧ d < m := small _ ((Multiset.mem_sort _).mp h)
  have lob {d : ℤ} (h : d ∈ lo) : 1 ≤ d ∧ d ≤ m := by
    rcases List.mem_append.mp h with h|h
    · have := sm h
      omega
    · simpa only [List.eq_of_mem_replicate h] using And.intro hm le_rfl
  have shb {d : ℤ} (h : d ∈ sh) : 0 ≤ d ∧ d < m := by
    rcases List.mem_append.mp h with h|h
    · have := List.eq_of_mem_replicate h
      omega
    · have := sm h
      omega
  have hib {d : ℤ} (h : d ∈ hi) : m < d ∧ d ≤ 2*m := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have := shb he
    dsimp [neg]
    omega
  have loOrd : lo.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨asc_order a,List.pairwise_replicate_of_refl,fun i hi j hj => (List.eq_of_mem_replicate hj) ▸ (sm hi).2.le⟩
  have shOrd : sh.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨List.pairwise_replicate_of_refl,asc_order a,fun i hi j hj => by have := List.eq_of_mem_replicate hi; have := (sm hj).1; omega⟩
  have hiOrd : hi.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr
    (List.pairwise_map.mpr (shOrd.imp (fun le => by dsimp [neg]; omega)))
  have leftOrd : (lo++mid).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨loOrd,List.pairwise_replicate_of_refl,fun i hi j hj => (List.eq_of_mem_replicate hj) ▸ (lob hi).2⟩
  have lbound {d : ℤ} (h : d ∈ lo++mid) : 1 ≤ d ∧ d ≤ m := by
    rcases List.mem_append.mp h with h|h
    · exact lob h
    · have := List.eq_of_mem_replicate h
      omega
  have order : src.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨leftOrd,hiOrd,fun i il j jr => (lbound il).2.trans (hib (List.mem_reverse.mp jr)).1.le⟩
  have bounds : bounded (2*m) src := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · have := lbound h
      omega
    · have := hib (List.mem_reverse.mp h)
      omega
  have same : bag src=halves m a (2*c) c := by
    change bag ((lo++mid)++hi.reverse)=_
    rw [bag_append,show bag hi.reverse=bag hi from Multiset.coe_reverse _]
    simp only [lo,mid,hi,sh,low,lag,halves,bag_append,bag_asc,bag_replicate,bag_map,
      Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,neg,sub_zero,two_mul,add_nsmul]
    ac_rfl
  have lr : lo.length=hi.length := by simp [lo,low,hi,lag,sh,Nat.add_comm]
  have rows := rows_peel m c (lo:=lo) (hi:=hi) lr (fun _ h => (lob h).2) (fun _ h => (hib h).1)
  let p := List.zipWith (fun x y => y-x) lo hi
  change Peel src p c at rows
  have gaps : p=(sums m a c).map neg := by
    change List.zipWith (fun x y => y-x) lo (sh.map neg)=(List.zipWith (· + ·) lo sh).map neg
    rw [List.zipWith_map_right,List.map_zipWith]
    congr 1
    funext x y
    dsimp [neg]
    ring
  change bag (reduced (2*m) (asc (halves m a (2*c) c)))=_
  rw [ordered_repr order same,reduced_peel (by omega) rows bounds,bag_append,bag_append,bag_replicate,
    bag_map,show bag p.reverse=bag p from Multiset.coe_reverse _,gaps,bag_map,Multiset.map_map]
  have inv : (fun d => 2*m-d) ∘ neg=id := by funext x; dsimp [neg]; ring
  rw [inv,Multiset.map_id]
  dsimp only [neg]
  ac_rfl

end OddCutRows
