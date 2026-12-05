import ClonedPermanent
import IntervalProducts
import WronskianOperators

/-! The labelled interval permanent is the original signed operator times its Wronskian. -/

noncomputable section
namespace WronskianGrowth
open Finset MvPolynomial

abbrev Row (n : ℕ) := ↥(rows (2*n+1))
abbrev Pos (n : ℕ) := Fin (2*n-1)
abbrev Col (n : ℕ) := Pos n × Fin n

def incidence (n : ℕ) (p : Row n) (j : Pos n) : ℕ :=
  if p.val.1 ≤ j.val+1 ∧ j.val+1 < p.val.2 then 1 else 0

def coordinate (m r : ℕ) : MvPolynomial (Fin m) ℕ :=
  if h : 0 < r ∧ r ≤ m then X ⟨r-1,by omega⟩ else 0

theorem coordinate_fin (m : ℕ) (j : Fin m) : coordinate m (j.val+1) = X j := by
  rw [coordinate, dif_pos ⟨by omega,by have := j.isLt; omega⟩]
  rfl

theorem row_polynomial (n : ℕ) (p : Row n) :
    ∑ j : Pos n, monomial (Finsupp.single j 1) (incidence n p j) =
      ∑ r ∈ Ico p.val.1 p.val.2, coordinate (2*n-1) r := by
  have term (j : Pos n) : monomial (Finsupp.single j 1) (incidence n p j) =
      if p.val.1 ≤ j.val+1 ∧ j.val+1 < p.val.2 then coordinate (2*n-1) (j.val+1) else 0 := by
    rw [coordinate_fin, incidence]
    split_ifs
    · rfl
    · simp
  rw [sum_congr rfl (fun j _ => term j), fin_sum_positions n
    (fun r => if p.val.1 ≤ r ∧ r < p.val.2 then coordinate (2*n-1) r else 0),
    ← sum_filter, interval_positions p.property]

theorem incidence_polynomial (n : ℕ) (hn : 0 < n) :
    linearProduct (incidence n) =
      Wronskian.intervalProduct (List.ofFn (X : Pos n → MvPolynomial (Pos n) ℕ)) := by
  have hs : segment (coordinate (2*n-1)) 1 (2*n-1) =
      List.ofFn (X : Pos n → MvPolynomial (Pos n) ℕ) := by
    rw [segment_ofFn]
    congr 1
    funext j
    rw [Nat.add_comm, coordinate_fin]
  rw [← hs, interval_product_rows n hn, linearProduct]
  simp_rw [row_polynomial]
  exact (prod_subtype (rows (2*n+1)) (fun _ => Iff.rfl) (fun p =>
    ∑ r ∈ Ico p.1 p.2, coordinate (2*n-1) r)).symm

theorem original_operator_permanent (n : ℕ) (hn : 0<n) :
    (Wronskian.superfactorial (2*n) : ℤ) * Wronskian.operatorConstant n =
      (bijectionSum (fun p (j : Col n) => incidence n p j.1) : ℕ) := by
  rw [cloned_permanent (incidence n) n, Fintype.card_fin, incidence_polynomial n hn,
    Wronskian.operatorConstant_eq n hn]
  exact_mod_cast Wronskian.constant_spec n hn

theorem card_rows (n : ℕ) (hn : 0<n) : Fintype.card (Row n) = n*(2*n-1) := by
  let h := 2*n+1
  have he : ((rows h).card : ℝ) = (n : ℝ) * (2*n-1 : ℕ) := calc
    _ = ∑ _p ∈ rows h, (1 : ℝ) := by simp
    _ = ∑ p ∈ rows h, ∑ r ∈ positions h, rowWeight h p r :=
      sum_congr rfl (fun _ hp => (rowWeight_sum hp).symm)
    _ = ∑ r ∈ positions h, (n : ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ hr => columnWeight_sum n hn hr)
    _ = _ := by simp [h, positions, mul_comm]
  rw [show Fintype.card (Row n) = (rows h).card from Fintype.card_coe _]
  exact_mod_cast he

theorem card_columns (n : ℕ) : Fintype.card (Col n) = n*(2*n-1) := by
  simp [Col, Pos, Nat.mul_comm]

def rowEquiv (n : ℕ) (hn : 0<n) : Row n ≃ Col n :=
  Fintype.equivOfCardEq ((card_rows n hn).trans (card_columns n).symm)

theorem square_reindex {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    {R : Type*} [CommSemiring R] (e : I ≃ L) (a : I → L → R) :
    bijectionSum a = Matrix.permanent (Matrix.of fun i j => a i (e j)) := by
  rw [← bijectionSum_square, bijectionSum, bijectionSum]
  exact (Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl I) e.symm) _ _
    (fun f => by simp [Equiv.equivCongr]))

end WronskianGrowth
