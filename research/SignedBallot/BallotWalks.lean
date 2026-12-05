import BallotInsertion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

namespace SignedBallot

open Equiv
open scoped BigOperators Classical

/-- Sum of the first k increments, in their chronological order. -/
def prefixSum {n : ℕ} (y : Fin n → ℝ) (k : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, if i.val < k.val then y i else 0

def legal {n : ℕ} (y : Fin n → ℝ) : Prop := ∀ k, prefixSum y k ≤ 0

theorem prefix_full {n : ℕ} (y : Fin n → ℝ) :
    prefixSum y (Fin.last n) = ∑ i, y i := by
  simp [prefixSum, Fin.is_lt]

theorem prefix_before_last {n : ℕ} (y : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    prefixSum y k.castSucc = prefixSum (fun i => y i.castSucc) k := by
  have hk : ¬ n < k.val := by omega
  unfold prefixSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, if_neg hk, add_zero]

theorem legal_last {n : ℕ} (y : Fin (n+1) → ℝ) :
    legal y ↔ legal (fun i => y i.castSucc) ∧ ∑ i, y i ≤ 0 := by
  constructor
  · intro h
    exact ⟨fun k => prefix_before_last y k ▸ h k.castSucc,
      prefix_full y ▸ h (Fin.last (n+1))⟩
  · rintro ⟨hp, ht⟩ k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rwa [prefix_full]
    · rw [prefix_before_last]
      exact hp i

/-- Even legal labelled permutations counted positively and odd ones negatively. -/
noncomputable def walkSum {n : ℕ} (x : Fin n → ℝ) : ℤ :=
  ∑ σ : Perm (Fin n), if legal (x ∘ σ) then (Perm.sign σ : ℤ) else 0

theorem legal_insertLast {n : ℕ} (x : Fin (n+1) → ℝ) (j : Fin (n+1)) (π : Perm (Fin n)) :
    legal (x ∘ insertLast j π) ↔ legal ((x ∘ j.succAbove) ∘ π) ∧ ∑ i, x i ≤ 0 := by
  rw [legal_last]
  simp only [Function.comp_apply, insertLast_castSucc, Equiv.sum_comp]
  rfl

theorem walk_deletion {n : ℕ} (x : Fin (n+1) → ℝ) :
    walkSum x = if ∑ i, x i ≤ 0 then
      ∑ j : Fin (n+1), (-1 : ℤ)^(n-j.val) * walkSum (x ∘ j.succAbove) else 0 := by
  rw [walkSum, sum_last]
  simp only [legal_insertLast]
  by_cases ht : ∑ i, x i ≤ 0
  · simp only [ht, and_true, if_true]
    apply Finset.sum_congr rfl
    intro j _
    rw [walkSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : legal ((x ∘ j.succAbove) ∘ π)
    · simp only [h, if_true, sign_insertLast]
    · simp [h]
  · simp [ht]

theorem walk_empty (x : Fin 0 → ℝ) : walkSum x = 1 := by
  have h : legal x := by
    intro k
    simp [prefixSum]
  simp [walkSum, h, Subsingleton.elim (α := Perm (Fin 0)) _ 1]

end SignedBallot
