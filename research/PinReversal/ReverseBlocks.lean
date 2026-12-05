import JointPinFormula
import ReverseWalk

namespace PinnedReversal

open Equiv Finset TreeWronskian
open scoped BigOperators Classical

noncomputable def reverseBlocks : (ds : List ℕ) → Perm (Fin ds.sum)
  | [] => 1
  | d::ds => finSumFinEquiv.permCongr ((Fin.revPerm (n:=d)).sumCongr (reverseBlocks ds))

theorem rev_left (d : ℕ) (ds : List ℕ) (i : Fin d) :
    reverseBlocks (d::ds) (i.castAdd ds.sum)=i.rev.castAdd ds.sum := by
  change finSumFinEquiv.permCongr ((Fin.revPerm (n:=d)).sumCongr (reverseBlocks ds)) (i.castAdd ds.sum)=_
  simp [Equiv.permCongr_apply]

theorem rev_right (d : ℕ) (ds : List ℕ) (i : Fin ds.sum) :
    reverseBlocks (d::ds) (i.natAdd d)=((reverseBlocks ds) i).natAdd d := by
  change finSumFinEquiv.permCongr ((Fin.revPerm (n:=d)).sumCongr (reverseBlocks ds)) (i.natAdd d)=_
  simp [Equiv.permCongr_apply]

theorem sign_rev (n : ℕ) : (Perm.sign (Fin.revPerm (n:=n)) : ℤ)=(-1 : ℤ)^(n/2) := by
  have ht : Perm.sign (Fin.revPerm (n:=n))=(-1 : ℤˣ)^triangleIndex n := by
    rw [Perm.sign_eq_prod_prod_Ioi]
    have hv (i : Fin n) : (∏ j ∈ Ioi i, (if (Fin.revPerm i)<(Fin.revPerm j) then (1 : ℤˣ) else -1))=
        (-1 : ℤˣ)^i.rev.val := by
      rw [prod_eq_pow_card (b := (-1 : ℤˣ)) (fun j hj => if_neg (by
        simpa only [Fin.revPerm_apply,Fin.rev_lt_rev] using (mem_Ioi.mp hj).not_gt)),Fin.card_Ioi]
      congr 1
      change n-1-i.val=n-(i.val+1)
      omega
    simp only [hv]
    rw [prod_pow_eq_pow_sum,triangleIndex]
    have hh := Equiv.sum_comp (Fin.revPerm (n:=n)) Fin.val
    rw [show (∑ i : Fin n, i.rev.val) = ∑ i : Fin n, i.val from hh]
  rw [ht]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
  have h : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases h with h|h
  · conv_lhs => arg 2; arg 1; rw [h]
    exact triangle_even _
  · conv_lhs => arg 2; arg 1; rw [h]
    exact triangle_odd _

theorem sign_reverseBlocks (ds : List ℕ) : (Perm.sign (reverseBlocks ds) : ℤ)=(-1 : ℤ)^(halves ds).sum := by
  induction ds with
  | nil =>
    change (Perm.sign (1 : Perm (Fin 0)) : ℤ)=(-1 : ℤ)^0
    rw [map_one]; rfl
  | cons d ds ih =>
    change (Perm.sign (finSumFinEquiv.permCongr ((Fin.revPerm (n:=d)).sumCongr (reverseBlocks ds))) : ℤ)=
      (-1 : ℤ)^(d/2+(halves ds).sum)
    rw [Perm.sign_permCongr,Perm.sign_sumCongr,Units.val_mul,sign_rev,ih,pow_add]

def blockWeight (q : ℕ) : (ds : List ℕ) → (Fin ds.sum → ℕ) → ℕ
  | [], _ => 1
  | d::ds, f => wordWeight q (List.ofFn (fun i : Fin d => f (i.castAdd ds.sum))).reverse 0 0 *
      blockWeight q ds (fun j => f (j.natAdd d))

private theorem list_revFn {n : ℕ} {A : Type*} (f : Fin n → A) :
    List.ofFn (fun i => f i.rev)=(List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_reverse,Fin.rev]
    congr 1
    apply Fin.ext
    dsimp
    omega

theorem block_reflection (q : ℕ) (ds : List ℕ) (f : Fin ds.sum → ℕ) (hf : ∀ i, f i≤2*q) :
    blockWeight q ds (fun i => 2*q-f (reverseBlocks ds i))=blockWeight q ds f := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change Fin (d+ds.sum) → ℕ at f
    change wordWeight q (List.ofFn (fun i : Fin d => 2*q-f (reverseBlocks (d::ds) (i.castAdd ds.sum)))).reverse 0 0 *
      blockWeight q ds (fun j => 2*q-f (reverseBlocks (d::ds) (j.natAdd d))) =
        wordWeight q (List.ofFn (fun i : Fin d => f (i.castAdd ds.sum))).reverse 0 0 * blockWeight q ds _
    simp only [rev_left,rev_right]
    rw [ih (fun j => f (j.natAdd d)) (fun j => hf _)]
    congr 1
    let v (i : Fin d) := f (i.castAdd ds.sum)
    have he : (List.ofFn (fun i : Fin d => 2*q-v i.rev)).reverse=reverseComplement q (List.ofFn v).reverse := by
      rw [list_revFn (fun i => 2*q-v i),List.reverse_reverse]
      simp [reverseComplement,List.map_reverse,List.map_ofFn,Function.comp_def]
    change wordWeight q (List.ofFn (fun i => 2*q-v i.rev)).reverse 0 0 = wordWeight q (List.ofFn v).reverse 0 0
    rw [he]
    apply (closed_reverse q _ _).symm
    intro e h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp h)
    exact hf _

end PinnedReversal
