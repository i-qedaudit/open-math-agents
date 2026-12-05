import ReverseBlocks

namespace PinnedReversal

open Equiv Finset TreeWronskian
open scoped BigOperators Classical

noncomputable def reflectPerm (ds : List ℕ) (π : Perm (Fin ds.sum)) : Perm (Fin ds.sum) :=
  Fin.revPerm * π * reverseBlocks ds

theorem reflect_sign (ds : List ℕ) (π : Perm (Fin ds.sum)) :
    (Perm.sign (reflectPerm ds π) : ℤ) = (-1 : ℤ)^(oddParts ds/2)*(Perm.sign π : ℤ) := by
  simp only [reflectPerm,map_mul,Units.val_mul,sign_rev,sign_reverseBlocks]
  have hs := parts_sum ds
  let k := (halves ds).sum
  have he : ds.sum/2+(halves ds).sum=2*k+oddParts ds/2 := by dsimp [k]; omega
  calc
    _ = ((-1 : ℤ)^(ds.sum/2)*(-1 : ℤ)^(halves ds).sum)*(Perm.sign π : ℤ) := by ring
    _ = _ := by rw [←pow_add,he,pow_add,(even_two_mul k).neg_one_pow,one_mul]

theorem reflect_weight (ds : List ℕ) (q : ℕ) (hm : ds.sum+1=2*q) (π : Perm (Fin ds.sum)) :
    blockWeight q ds (fun i => (reflectPerm ds π i).val+1) =
      blockWeight q ds (fun i => (π i).val+1) := by
  have he (i : Fin ds.sum) : (reflectPerm ds π i).val+1=2*q-((π (reverseBlocks ds i)).val+1) := by
    change ((π (reverseBlocks ds i)).rev).val+1=_
    have hb := (π (reverseBlocks ds i)).isLt
    change ds.sum-((π (reverseBlocks ds i)).val+1)+1=_
    omega
  simp_rw [he]
  exact block_reflection q ds (fun i => (π i).val+1) (fun i => by have := (π i).isLt; omega)

noncomputable def signedSum (ds : List ℕ) (q : ℕ) : ℤ :=
  ∑ π : Perm (Fin ds.sum), (Perm.sign π : ℤ)*(blockWeight q ds (fun i => (π i).val+1) : ℤ)

/-- Complementing the degrees and reversing each arm acts by the indicated sign on the integral sum. -/
theorem reflection_identity (ds : List ℕ) (q : ℕ) (hm : ds.sum+1=2*q) :
    signedSum ds q=(-1 : ℤ)^(oddParts ds/2)*signedSum ds q := by
  have hinj : Function.Injective (reflectPerm ds) := fun _ _ he => mul_left_cancel (mul_right_cancel he)
  let E := Equiv.ofBijective (reflectPerm ds) (Finite.injective_iff_bijective.mp hinj)
  let F (π : Perm (Fin ds.sum)) := (Perm.sign π : ℤ)*(blockWeight q ds (fun i => (π i).val+1) : ℤ)
  change (∑ π, F π)=(-1)^(oddParts ds/2)*(∑ π, F π)
  calc
    _ = ∑ π, F (E π) := (Equiv.sum_comp E F).symm
    _ = _ := ?_
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  change (Perm.sign (reflectPerm ds π) : ℤ)*(blockWeight q ds (fun i => (reflectPerm ds π i).val+1) : ℤ)=_
  rw [reflect_sign,reflect_weight ds q hm]
  unfold F
  ring

/-- Exact vanishing at any derivative order when the number of odd spacings is 3 modulo 4. -/
theorem three_mod_four (ds : List ℕ) (q : ℕ) (hm : ds.sum+1=2*q) (h : oddParts ds%4=3) :
    signedSum ds q=0 := by
  have hodd : Odd (oddParts ds/2) := ⟨oddParts ds/4,by omega⟩
  have he := reflection_identity ds q hm
  rw [hodd.neg_one_pow,neg_one_mul] at he
  omega

end PinnedReversal
