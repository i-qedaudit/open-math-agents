import LeafExtraction

namespace TreeWronskian.ParentTree

open Finset MvPolynomial Wronskian Equiv
open scoped BigOperators Classical

/-- Each leaf contributes a falling factorial; its residual degree is added to the parent. -/
def fallingTree (q : ℕ) : {m : ℕ} → ParentTree m → (Fin (m+1) → ℕ) → ℕ
  | 0, _, e => if e 0=0 then 1 else 0
  | m+1, T, e =>
    let b := e (Fin.last (m+1))
    b.descFactorial q * fallingTree q T.truncate
      (movePower (fun j => e j.castSucc) (T.earlierParent (Fin.last m)) (b-q))

theorem fallingTree_eq {m : ℕ} (T : ParentTree m) (q : ℕ) (e : Fin (m+1) → ℕ) :
    (fallingTree q T e : ℤ)=(q.factorial : ℤ)^m * T.uniformRow q e := by
  induction m with
  | zero => by_cases h : e 0=0 <;> simp [fallingTree,row_at_root,h]
  | succ m ih =>
    rw [fallingTree,Nat.cast_mul,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,ih,leaf_coefficient,pow_succ]
    ring

theorem vand_rows {m : ℕ} (T : ParentTree m) :
    orderedVand T.revPoint = ∑ σ : Perm (Fin (m+1)), C (Perm.sign σ : ℤ) *
      T.rowMonomial (fun i => (σ i).val) := by
  rw [←vand_ordered,vand_det,←Matrix.det_transpose,Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  simp [rowMonomial,Units.smul_def,zsmul_eq_mul,Matrix.vandermonde_apply]

theorem coeff_reversed {m : ℕ} (T : ParentTree m) (q : ℕ) :
    coeff (uniform q) (orderedVand T.revPoint)=T.coefficient ℤ q := by
  let r := rename (Fin.revPerm : Perm (Fin m)) (R:=ℤ)
  have h (i : Fin (m+1)) : r (T.position X i)=T.revPoint i := by
    change r.toRingHom (T.position X i)=_
    rw [map_position]
    congr 1
    funext j
    simp [r]
  have he : r (orderedVand (T.position X))=orderedVand T.revPoint := by
    simp only [orderedVand,map_prod,map_sub,h]
  rw [←he]
  have hu : (uniform (ι:=Fin m) q).mapDomain (Fin.revPerm : Perm (Fin m))=uniform q := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  unfold coefficient r
  conv_lhs => arg 1; rw [←hu]
  exact coeff_rename_mapDomain _ Fin.revPerm.injective _ _

theorem coefficient_rows {m : ℕ} (T : ParentTree m) (q : ℕ) :
    T.coefficient ℤ q = ∑ σ : Perm (Fin (m+1)), (Perm.sign σ : ℤ)*T.uniformRow q (fun i => (σ i).val) := by
  rw [←coeff_reversed,vand_rows,coeff_sum]
  exact sum_congr rfl fun σ _ => coeff_C_mul ..

theorem signed_tree_weights {m : ℕ} (T : ParentTree m) (q : ℕ) :
    (∑ σ : Perm (Fin (m+1)), (Perm.sign σ : ℤ)*(fallingTree q T (fun i => (σ i).val) : ℤ)) =
      (q.factorial : ℤ)^m * T.coefficient ℤ q := by
  rw [coefficient_rows,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [fallingTree_eq]
  ring

end TreeWronskian.ParentTree
