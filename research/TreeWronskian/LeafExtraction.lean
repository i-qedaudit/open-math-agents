import TreeExpansion
import TreeCoefficient

namespace TreeWronskian.ParentTree

open Equiv Finset MvPolynomial Wronskian
open scoped BigOperators Classical

def earlierParent {m : ℕ} (T : ParentTree (m+1)) (j : Fin (m+1)) : Fin (m+1) :=
  ⟨(T.parent j).val,by have h := T.before j; change (T.parent j).val<j.val+1 at h; omega⟩

theorem earlierParent_cast {m : ℕ} (T : ParentTree (m+1)) (j : Fin (m+1)) :
    (T.earlierParent j).castSucc=T.parent j := Fin.ext rfl

def truncate {m : ℕ} (T : ParentTree (m+1)) : ParentTree m where
  parent j := T.earlierParent j.castSucc
  before j := T.before j.castSucc

noncomputable def revPoint {m : ℕ} (T : ParentTree m) (i : Fin (m+1)) : MvPolynomial (Fin m) ℤ :=
  T.position (fun j => X j.rev) i

theorem map_revPoint_cast {m : ℕ} (T : ParentTree (m+1)) (i : Fin (m+1)) :
    finSuccEquiv ℤ m (T.revPoint i.castSucc)=Polynomial.C (T.truncate.revPoint i) := by
  refine (measure (fun i : Fin (m+1) => i.val)).wf.induction
    (C := fun i => finSuccEquiv ℤ m (T.revPoint i.castSucc)=Polynomial.C (T.truncate.revPoint i)) i ?_
  intro k ih
  revert ih
  refine Fin.cases (by simp [revPoint,position_zero]) (fun j ih => ?_) k
  change finSuccEquiv ℤ m (T.position _ j.castSucc.succ)=Polynomial.C (T.truncate.position _ j.succ)
  rw [position_succ,position_succ,map_add,map_add,Fin.rev_castSucc,finSuccEquiv_X_succ]
  congr 1
  change finSuccEquiv ℤ m (T.revPoint (T.parent j.castSucc))=Polynomial.C (T.truncate.revPoint (T.truncate.parent j))
  rw [←T.earlierParent_cast]
  exact ih _ (T.truncate.before j)

theorem map_revPoint_last {m : ℕ} (T : ParentTree (m+1)) :
    finSuccEquiv ℤ m (T.revPoint (Fin.last (m+1))) =
      Polynomial.X+Polynomial.C (T.truncate.revPoint (T.earlierParent (Fin.last m))) := by
  change finSuccEquiv ℤ m (T.position _ (Fin.last m).succ)=_
  rw [position_succ,map_add,Fin.rev_last,finSuccEquiv_X_zero,add_comm,←T.earlierParent_cast]
  exact congrArg (Polynomial.X+·) (T.map_revPoint_cast _)

noncomputable def rowMonomial {m : ℕ} (T : ParentTree m) (e : Fin (m+1) → ℕ) :=
  ∏ v, T.revPoint v ^ e v

noncomputable def uniformRow {m : ℕ} (T : ParentTree m) (q : ℕ) (e : Fin (m+1) → ℕ) : ℤ :=
  coeff (uniform q) (T.rowMonomial e)

def movePower {n : ℕ} (e : Fin n → ℕ) (p : Fin n) (b : ℕ) (i : Fin n) := e i + if i=p then b else 0

theorem row_movePower {m : ℕ} (T : ParentTree m) (e : Fin (m+1) → ℕ) (p : Fin (m+1)) (b : ℕ) :
    T.rowMonomial (movePower e p b)=T.rowMonomial e * T.revPoint p ^ b := by
  unfold rowMonomial movePower
  simp only [pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single p]
  · simp
  · intro i _ h; simp [h]
  · simp

/-- Eliminate the edge variable of the largest leaf and move its residual exponent to its parent. -/
theorem leaf_coefficient {m : ℕ} (T : ParentTree (m+1)) (q : ℕ) (e : Fin (m+2) → ℕ) :
    T.uniformRow q e = ((e (Fin.last (m+1))).choose q : ℤ) * T.truncate.uniformRow q
      (movePower (fun i => e i.castSucc) (T.earlierParent (Fin.last m)) (e (Fin.last (m+1))-q)) := by
  classical
  let b := e (Fin.last (m+1))
  let p := T.earlierParent (Fin.last m)
  let e' (i : Fin (m+1)) := e i.castSucc
  have hu : (uniform q : Fin (m+1) →₀ ℕ)=(uniform q : Fin m →₀ ℕ).cons q := by
    ext i
    refine Fin.cases (by rfl) (fun i => ?_) i
    rfl
  unfold uniformRow
  rw [hu,←finSuccEquiv_coeff_coeff]
  have hpoly : finSuccEquiv ℤ m (T.rowMonomial e)=Polynomial.C (T.truncate.rowMonomial e')*
      (Polynomial.X + Polynomial.C (T.truncate.revPoint p))^b := by
    unfold rowMonomial
    rw [Fin.prod_univ_castSucc,map_mul,map_prod,map_pow,map_revPoint_last, map_prod]
    simp only [map_pow,map_revPoint_cast]
    rfl
  rw [hpoly,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow,row_movePower]
  change coeff _ (_ * (_ ^ (b-q)*(b.choose q : MvPolynomial (Fin m) ℤ))) = (b.choose q : ℤ) * coeff _ _
  rw [←mul_assoc,←map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin m) ℤ),mul_comm _ (C _),coeff_C_mul]

theorem row_at_root (T : ParentTree 0) (q : ℕ) (e : Fin 1 → ℕ) :
    T.uniformRow q e = if e 0=0 then 1 else 0 := by
  have he : (Wronskian.uniform (ι := Fin 0) q)=0 := Subsingleton.elim _ _
  by_cases h : e 0=0 <;> simp [uniformRow,rowMonomial,revPoint,position_zero,he,h,zero_pow]

end TreeWronskian.ParentTree
