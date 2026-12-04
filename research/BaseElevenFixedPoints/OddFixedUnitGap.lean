import OddCutRows

/-! Pairing the sorted core. A positive last lower-digit multiplicity supplies a unit gap. -/
namespace OddFixedUnitGap
open KaprekarDigits KaprekarWidth LiftCore LiftBags OddFixedPairs OddCutRows

theorem pairing {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    Peel (asc (halves m a (2*c) c)) ((sums m a c).map (fun j => 2*m-j)) c := by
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
  rw [ordered_repr order same]
  simpa only [gaps,neg] using rows

theorem unit_sum {m : ℤ} {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (hit : m-1∈a) {c : ℕ} (hc : 0 < c) :
    2*m-1∈sums m a c := by
  let A := asc a
  have mem : m-1∈A := (Multiset.mem_sort _).mpr hit
  have ne : A≠[] := List.ne_nil_of_mem mem
  have last : A.getLast ne=m-1 := by
    have upper := (small _ ((Multiset.mem_sort _).mp (List.getLast_mem ne))).2
    have lower := (asc_order a).rel_getLast mem
    change m-1 ≤ A.getLast ne at lower
    omega
  let tail := A.dropLast
  have e : tail++[m-1]=A := by rw [←last]; exact List.dropLast_append_getLast ne
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let lo := A++List.replicate r m
  let sh := List.replicate (r+1) (0:ℤ)++tail
  have l : low m a (r+1)=lo++[m] := by simp [low,lo,A,List.replicate_succ' (a:=m)]
  have h : lag a (r+1)=sh++[m-1] := by
    change List.replicate (r+1) 0++A=_
    simp only [sh,List.append_assoc,e]
  have len := congrArg List.length e
  have same : lo.length=sh.length := by simp [lo,sh]; simp at len; omega
  rw [sums,l,h,List.zipWith_append same]
  apply List.mem_append_right
  simp [show m+(m-1)=2*m-1 by ring]

theorem one {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m)
    (hit : m-1∈a) {c : ℕ} (hc : 0 < c) : (1:ℤ)∈diffs (asc (halves m a (2*c) c)) := by
  rw [diffs_peel (pairing hm small c)]
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨_,unit_sum small hit hc,by ring⟩

theorem bounded_halves {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (c : ℕ) :
    bounded (2*m) (asc (halves m a (2*c) c)) := by
  intro d hd
  have h := (Multiset.mem_sort _).mp hd
  change d∈a+((2*c) • {m})+a.map (fun j => 2*m-j)+c • {2*m} at h
  simp only [Multiset.mem_add,Multiset.mem_nsmul,Multiset.mem_singleton,Multiset.mem_map] at h
  rcases h with ((low|mid)|⟨j,hj,eq⟩)|top
  · have := small _ low; omega
  · omega
  · have := small _ hj; omega
  · omega


end OddFixedUnitGap
