import MarkedSteps

namespace PinnedReversal

open Equiv Finset TreeWronskian TreeWronskian.ParentTree
open scoped BigOperators Classical

theorem original_sum (ds : List ℕ) (q : ℕ) :
    (∑ σ : Perm (Fin (ds.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk q (armStarts ds) (fun i => (σ i).val) 0 : ℤ))=signedSum ds q := by
  let F (σ : Perm (Fin (ds.sum+1))) := (Perm.sign σ : ℤ)*
    (pinnedWalk q (armStarts ds) (fun i => (σ i).val) 0 : ℤ)
  change (∑ σ,F σ)=_
  rw [←Equiv.sum_comp (@Perm.decomposeFin ds.sum).symm F,Fintype.sum_prod_type,sum_eq_single (0 : Fin (ds.sum+1))]
  · unfold signedSum
    refine sum_congr rfl fun π _ => ?_
    simp [F,pinned_blocks]
  · intro v _ hv
    exact sum_eq_zero fun π _ => by simp [F,pinned_blocks,hv]
  · simp

theorem pinned_sum_zero (ds : List ℕ) (q : ℕ) (hm : ds.sum+1=2*q) (ho : oddParts ds%4=3) :
    (∑ σ : Perm (Fin (ds.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk q (armStarts ds) (fun i => (σ i).val) 0 : ℤ))=0 := by
  rw [original_sum,three_mod_four ds q hm ho]

theorem spider_coefficient_zero (ds : List ℕ) (q : ℕ) (hm : ds.sum+1=2*q) (ho : oddParts ds%4=3) :
    (spiderTree (armStarts ds)).coefficient ℤ q=0 := by
  have h := pinned_sum_zero ds q hm ho
  rw [signed_pinned_coefficient] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem reading_sum_zero (ds : List ℕ) (q : ℕ) (hm : ds.sum+1=2*q) (ho : oddParts ds%4=3) :
    (∑ σ : Perm (Fin (ds.reverse.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk q (armStarts ds.reverse) (fun i => (σ i).val) 0 : ℤ))=0 := by
  apply pinned_sum_zero ds.reverse q (by simpa using hm)
  simpa [oddParts,List.map_reverse] using ho

end PinnedReversal
