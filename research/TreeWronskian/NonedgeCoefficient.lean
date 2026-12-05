import MatchingSupport
import GridCoefficient

namespace TreeWronskian

open Finset MvPolynomial Wronskian
open scoped BigOperators Classical

/-- Number the vertices so that every nonroot vertex has an earlier neighbor. -/
def earlier {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ j, 0<j.val → ∃ i, i<j ∧ G.Adj i j

noncomputable def lowerNonedges {n : ℕ} (G : SimpleGraph (Fin n)) (j : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => i<j ∧ ¬G.Adj i j)

theorem lower_card {n : ℕ} (G : SimpleGraph (Fin n)) (hc : earlier G) (j : Fin n) :
    (lowerNonedges G j).card ≤ j.val-1 := by
  have hsub : lowerNonedges G j ⊆ Iio j := fun i hi => mem_Iio.mpr (mem_filter.mp hi).2.1
  by_cases hz : 0<j.val
  · obtain ⟨a,ha,hg⟩ := hc j hz
    have he : lowerNonedges G j ⊆ (Iio j).erase a := by
      intro i hi
      apply mem_erase.mpr
      refine ⟨?_,hsub hi⟩
      rintro rfl
      exact (mem_filter.mp hi).2.2 hg
    have h := card_le_card he
    rwa [card_erase_of_mem (mem_Iio.mpr ha),Fin.card_Iio] at h
  · have h := card_le_card hsub
    rw [Fin.card_Iio] at h
    omega

theorem column_product {n : ℕ} {R : Type*} [CommRing R] (G : SimpleGraph (Fin n)) (f : Fin n → R) :
    nonedgeProduct G f = ∏ j, ∏ i ∈ lowerNonedges G j, (f j-f i) := by
  unfold nonedgeProduct lowerNonedges
  rw [prod_comm]
  simp only [prod_filter]

theorem prior_count (m : ℕ) : (∑ j : Fin (m+1), (j.val-1)) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.choose_succ_succ,Nat.choose_one_right, show Nat.succ 1 = 2 by decide]
    omega

theorem nonedge_degree {m : ℕ} {K ι : Type*} [Field K] (G : SimpleGraph (Fin (m+1))) (hc : earlier G)
    (pos : Fin (m+1) → MvPolynomial ι K) (hlin : ∀ i, (pos i).totalDegree ≤ 1) :
    (nonedgeProduct G pos).totalDegree ≤ m.choose 2 := by
  classical
  rw [column_product,← prior_count]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun j _ => ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ lowerNonedges G j, 1 :=
      sum_le_sum fun i _ => (totalDegree_sub _ _).trans (max_le (hlin j) (hlin i))
    _ ≤ _ := by simpa using lower_card G hc j

theorem eval_nonedge {n : ℕ} {R ι : Type*} [CommRing R] (G : SimpleGraph (Fin n))
    (pos : Fin n → MvPolynomial ι R) (t : ι → R) :
    eval t (nonedgeProduct G pos) = nonedgeProduct G (fun i => eval t (pos i)) := by
  classical
  simp [column_product]

/-- Over a field of q elements, a triangle-free connected graph on 2q ordered vertices
without a perfect matching contributes zero to the central coefficient. -/
theorem reduced_vanish {m : ℕ} {K : Type*} [Field K] [Fintype K] (hm : m+1=2*Fintype.card K)
    (G : SimpleGraph (Fin (m+1))) (hc : earlier G) (hg : triangleFree G) (hn : ¬perfectMatching G)
    (pos : Fin (m+1) → MvPolynomial (Fin m) K) (hlin : ∀ i, (pos i).totalDegree ≤ 1) :
    (nonedgeProduct G pos).coeff (uniform (Fintype.card K-1)) = 0 := by
  classical
  have hdegree : m.choose 2 = m*(Fintype.card K-1) := by
    have he : m-1=2*(Fintype.card K-1) := by omega
    rw [Nat.choose_two_right,he,show m*(2*(Fintype.card K-1))=(m*(Fintype.card K-1))*2 by ring]
    exact Nat.mul_div_cancel _ (by decide)
  have he := grid_coefficient (nonedgeProduct G pos)
    (by simpa [hdegree] using nonedge_degree G hc pos hlin)
  have hz (t : Fin m → K) : eval t (nonedgeProduct G pos)=0 := by
    rw [eval_nonedge]
    exact nonedge_zero_without_matching hm G hg hn _
  simp only [hz,sum_const_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end TreeWronskian
