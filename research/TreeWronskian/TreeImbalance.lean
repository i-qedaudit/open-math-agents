import TreeCoefficient
import TreeExpansion
import Survivors

namespace TreeWronskian.ParentTree

open Equiv Finset MvPolynomial Wronskian
open scoped BigOperators Classical

theorem position_cons {m : ℕ} {R : Type*} [AddMonoid R] (T : ParentTree m) (t : Fin m → R) :
    Fin.cons (0:R) (fun j => T.position t j.succ) = T.position t := by
  funext v
  refine Fin.cases (by simp [position_zero]) (fun j => ?_) v
  simp

theorem position_diff {m : ℕ} {R : Type*} [AddCommGroup R] (T : ParentTree m) (v : Fin (m+1) → R)
    (h0 : v 0=0) : T.position (fun j => v j.succ-v (T.parent j))=v := by
  funext b
  refine (measure (fun j : Fin (m+1) => j.val)).wf.induction
    (C := fun b => T.position (fun j => v j.succ-v (T.parent j)) b=v b) b ?_
  intro i ih
  revert ih
  refine Fin.cases (by simp [position_zero,h0]) (fun j ih => ?_) i
  rw [position_succ,ih _ (T.before j)]
  abel

noncomputable def positionsEquiv {m : ℕ} {R : Type*} [AddCommGroup R] (T : ParentTree m) :
    (Fin m → R) ≃ (Fin m → R) where
  toFun t i := T.position t i.succ
  invFun y i := (Fin.cons (0:R) y : Fin (m+1) → R) i.succ - (Fin.cons (0:R) y : Fin (m+1) → R) (T.parent i)
  left_inv t := by
    funext i
    dsimp only
    rw [position_cons,position_succ]
    abel
  right_inv y := by
    funext i
    dsimp only
    rw [position_diff T (Fin.cons (0:R) y : Fin (m+1) → R) (by simp)]
    simp

def shuffleValues {m : ℕ} {R : Type*} (σ : Perm (Fin (m+1))) (x : R) (y : Fin m → R) (i : Fin m) : R :=
  (Fin.cons x y : Fin (m+1) → R) (σ i.succ)

theorem cons_shuffle {m : ℕ} {R : Type*} (σ : Perm (Fin (m+1))) (h : σ 0=0) (x : R) (y : Fin m → R) :
    Fin.cons x (shuffleValues σ x y) = (Fin.cons x y : Fin (m+1) → R) ∘ σ := by
  funext v
  refine Fin.cases (by simp [h]) (fun j => ?_) v
  simp [shuffleValues]

def valueEquiv {m : ℕ} {R : Type*} (σ : Perm (Fin (m+1))) (h : σ 0=0) (x : R) : (Fin m → R) ≃ (Fin m → R) where
  toFun := shuffleValues σ x
  invFun := shuffleValues σ.symm x
  left_inv y := by
    funext i
    change (Fin.cons x (shuffleValues σ x y) : Fin (m+1) → R) (σ.symm i.succ)=y i
    rw [cons_shuffle σ h]
    simp
  right_inv y := by
    have hinv : σ.symm 0=0 := σ.injective (by simp [h])
    funext i
    change (Fin.cons x (shuffleValues σ.symm x y) : Fin (m+1) → R) (σ i.succ)=y i
    rw [cons_shuffle σ.symm hinv]
    simp

theorem path_grid {m : ℕ} (K : Type*) [Field K] [Fintype K] (hm : m+1=2*Fintype.card K)
    (σ : Perm (Fin (m+1))) (h : σ 0=0) :
    (∑ y : Fin m → K, pathTerm (Fin.cons (0:K) y) σ) = -((Perm.sign σ : ℤ) : K) := by
  classical
  let F (y : Fin m → K) := far (0::List.ofFn y)
  have he (y : Fin m → K) : pathTerm (Fin.cons 0 y) σ = ((Perm.sign σ : ℤ) : K) * F (valueEquiv σ h 0 y) := by
    unfold pathTerm F
    rw [List.ofFn_succ,h]
    rfl
  simp_rw [he]
  rw [←mul_sum,Equiv.sum_comp]
  have hv := sum_far_grid (0:K)
  rw [show 2*Fintype.card K-1=m by omega,grid,sum_image List.ofFn_injective.injOn] at hv
  change (∑ y : Fin m → K, F y) = -1 at hv
  rw [hv,mul_neg_one]

theorem tree_grid {m : ℕ} (T : ParentTree m) (K : Type*) [Field K] [Fintype K] (hm : m+1=2*Fintype.card K) :
    (∑ t : Fin m → K, nonedgeProduct T.graph (T.position t)) = -(T.imbalance : K) := by
  classical
  let F (y : Fin m → K) := nonedgeProduct T.graph (Fin.cons (0:K) y)
  have he (t : Fin m → K) : nonedgeProduct T.graph (T.position t) = F (T.positionsEquiv t) := by
    unfold F
    rw [←T.position_cons t]
    rfl
  simp_rw [he]
  rw [Equiv.sum_comp]
  unfold F
  simp_rw [full_expansion T]
  rw [sum_comm]
  unfold imbalance
  push_cast
  rw [←sum_neg_distrib]
  exact sum_congr rfl fun σ hs => path_grid K hm σ (mem_filter.mp hs).2.1

/-- The prime-power central coefficient equals the sign imbalance of the vertex orderings. -/
theorem coefficient_imbalance {m : ℕ} (T : ParentTree m) (K : Type*) [Field K] [Fintype K]
    (hm : m+1=2*Fintype.card K) : T.coefficient K (Fintype.card K) = (T.imbalance : K) := by
  classical
  let P := nonedgeProduct T.graph (T.position (X : Fin m → MvPolynomial (Fin m) K))
  have hbound : m.choose 2 = m*(Fintype.card K-1) := by
    have he : m-1=2*(Fintype.card K-1) := by omega
    rw [Nat.choose_two_right,he,show m*(2*(Fintype.card K-1))=(m*(Fintype.card K-1))*2 by ring]
    exact Nat.mul_div_cancel _ (by decide)
  have hg := grid_coefficient P (by simpa [P,hbound] using nonedge_degree T.graph T.graph_earlier _ (T.position_degree (K:=K)))
  have he (t : Fin m → K) : eval t P = nonedgeProduct T.graph (T.position t) := by
    unfold P
    rw [eval_nonedge]
    have hfun : (eval t) ∘ (X : Fin m → MvPolynomial (Fin m) K) = t := by
      funext i
      change eval t (X i : MvPolynomial (Fin m) K)=t i
      simp
    simp only [T.map_position,hfun]
  have hodd : Odd m := ⟨Fintype.card K-1,by omega⟩
  simp only [he,Fintype.card_fin,hodd.neg_one_pow,neg_one_mul,tree_grid T K hm] at hg
  rw [remove_tree_edges T K _ Fintype.card_pos]
  exact (neg_injective hg).symm

theorem prime_power_imbalance {m : ℕ} (T : ParentTree m) (p a : ℕ) [Fact p.Prime]
    (ha : a≠0) (hm : m+1=2*p^a) : T.coefficient ℤ (p^a) ≡ T.imbalance [ZMOD p] := by
  let K := GaloisField p a
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K=p^a := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p a ha
  apply (CharP.intCast_eq_intCast K p).mp
  change (Int.castRingHom K) (T.coefficient ℤ (p^a))=(T.imbalance : K)
  rw [map_coefficient,←hc]
  exact coefficient_imbalance T K (by simpa [hc] using hm)

end TreeWronskian.ParentTree
