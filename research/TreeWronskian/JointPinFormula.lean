import ArmOrders

namespace TreeWronskian

open Equiv Finset ParentTree
open scoped BigOperators Classical

def ranksRespect {m : ℕ} (T : ParentTree m) (r : Perm (Fin (m+1))) : Prop :=
  ∀ j : Fin m, r (T.parent j)<r j.succ

theorem imbalance_ranks {m : ℕ} (T : ParentTree m) : T.imbalance =
    ∑ r : Perm (Fin (m+1)), if r 0=0 ∧ ranksRespect T r then (Perm.sign r : ℤ) else 0 := by
  classical
  let F (r : Perm (Fin (m+1))) := if r 0=0 ∧ ranksRespect T r then (Perm.sign r : ℤ) else 0
  have he (σ : Perm (Fin (m+1))) : σ ∈ T.extensionPerms ↔ σ.symm 0=0 ∧ ranksRespect T σ.symm := by
    constructor
    · intro hs
      exact ⟨σ.injective (by simp [(mem_filter.mp hs).2.1]),(T.extension_order σ).mp hs⟩
    · exact fun h => (T.extension_order σ).mpr h.2
  calc
    _ = ∑ σ : Perm (Fin (m+1)), if σ ∈ T.extensionPerms then (Perm.sign σ : ℤ) else 0 := by
      rw [←sum_filter]
      simp [imbalance]
    _ = ∑ σ : Perm (Fin (m+1)), F σ.symm := by
      refine sum_congr rfl fun σ _ => ?_
      unfold F
      by_cases h : σ ∈ T.extensionPerms
      · rw [if_pos h,if_pos ((he σ).mp h)]
        simp
      · rw [if_neg h,if_neg (fun hh => h ((he σ).mpr hh))]
    _ = _ := Equiv.sum_comp (Equiv.inv (Perm (Fin (m+1)))) F

theorem ranks_arms (ds : List ℕ) (π : Perm (Fin ds.sum)) :
    ranksRespect (spiderTree (armStarts ds)) (Perm.decomposeFin.symm (0,π)) ↔ orderedBlocks ds π := by
  rw [ordered_arms]
  have hp (i : Fin ds.sum) (hi : armStarts ds i=false) :
      i.castSucc=(prevSlot i).succ := by
    have hz : 0 < i.val := Nat.pos_of_ne_zero (fun h => by simp [start_at_zero ds i h] at hi)
    apply Fin.ext
    change i.val=i.val-1+1
    omega
  constructor
  · intro h i hi
    have hg := h i
    simpa [spiderTree,hi,hp i hi] using hg
  · intro h i
    cases hi : armStarts ds i with
    | false => simpa [spiderTree,hi,hp i hi] using h i hi
    | true => simp [spiderTree,hi]

theorem spider_imbalance (ds : List ℕ) : (spiderTree (armStarts ds)).imbalance=blockSum ds := by
  rw [imbalance_ranks]
  let T := spiderTree (armStarts ds)
  let F (r : Perm (Fin (ds.sum+1))) := if r 0=0 ∧ ranksRespect T r then (Perm.sign r : ℤ) else 0
  change (∑ r, F r)=_
  rw [←Equiv.sum_comp (@Perm.decomposeFin ds.sum).symm F,Fintype.sum_prod_type,sum_eq_single (0 : Fin (ds.sum+1))]
  · unfold blockSum
    refine sum_congr rfl fun π _ => ?_
    unfold F T
    by_cases h : orderedBlocks ds π
    · simp [h,(ranks_arms ds π).mpr h]
    · have hh : ¬ranksRespect (spiderTree (armStarts ds)) (Perm.decomposeFin.symm (0,π)) :=
        fun he => h ((ranks_arms ds π).mp he)
      simp [h,hh]
  · intro v _ hv
    exact sum_eq_zero fun π _ => by simp [F,hv]
  · simp

theorem factorials_multinomial (ds : List ℕ) :
    (ds.map Nat.factorial).prod * ds.multinomial = ds.sum.factorial := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons,List.multinomial_cons,List.sum_cons]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d ds.sum)
    rw [Nat.add_sub_cancel_left] at h
    calc
      _ = (d+ds.sum).choose d*d.factorial*((ds.map Nat.factorial).prod*ds.multinomial) := by ring
      _ = _ := by rw [ih,h]

theorem multinomial_quotient (ds : List ℕ) : ds.multinomial=ds.sum.factorial/(ds.map Nat.factorial).prod := by
  have hpos : 0<(ds.map Nat.factorial).prod := List.prod_pos (by simpa using fun i (_ : i ∈ ds) => Nat.factorial_pos i)
  rw [←factorials_multinomial ds,Nat.mul_div_cancel_left _ hpos]

/-- Closed prime-power formula for the signed sum of original falling weights at arbitrary cuts. -/
theorem joint_pin_formula (ds : List ℕ) (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : ds.sum+1=2*p^a) :
    (∑ σ : Perm (Fin (ds.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk (p^a) (armStarts ds) (fun i => (σ i).val) 0 : ℤ)) / (((p^a).factorial : ℤ)^ds.sum) ≡
      (if oddParts ds=1 then (((p^a-1).factorial/((halves ds).map Nat.factorial).prod : ℕ) : ℤ) else 0) [ZMOD p] := by
  have h := pinned_weight_congruence p a ha hm (armStarts ds)
  rw [spider_imbalance,blockSum_formula] at h
  have hs := parts_sum ds
  by_cases ho : oddParts ds=1
  · have hh : (halves ds).sum=p^a-1 := by omega
    simpa [ho,multinomial_quotient,hh] using h
  · simpa [ho,show ¬oddParts ds≤1 by omega] using h

/-- The spacings are listed in derivative order, from the first applied derivative to the last. -/
theorem joint_pin_reading_order (ds : List ℕ) (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : ds.sum+1=2*p^a) :
    (∑ σ : Perm (Fin (ds.reverse.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk (p^a) (armStarts ds.reverse) (fun i => (σ i).val) 0 : ℤ)) / (((p^a).factorial : ℤ)^ds.reverse.sum) ≡
      (if oddParts ds=1 then (((p^a-1).factorial/((halves ds).map Nat.factorial).prod : ℕ) : ℤ) else 0) [ZMOD p] := by
  have h := joint_pin_formula ds.reverse p a ha (by simpa using hm)
  have ho : oddParts ds.reverse=oddParts ds := by simp [oddParts,List.map_reverse]
  have hh : ((halves ds.reverse).map Nat.factorial).prod=((halves ds).map Nat.factorial).prod := by
    simp [halves,List.map_reverse]
  simpa only [ho,hh] using h

end TreeWronskian
