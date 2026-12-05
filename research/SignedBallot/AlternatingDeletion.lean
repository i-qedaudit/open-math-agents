import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred

namespace SignedBallot

open scoped BigOperators

/-- The indicator for alternating bits starting with the prescribed bit. -/
def indicator (b : Bool) : {n : ℕ} → (Fin n → Bool) → ℤ
  | 0, _ => 1
  | n+1, w => if w 0 = b then indicator (!b) (fun i : Fin n => w i.succ) else 0

theorem indicator_values {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    indicator b w = 0 ∨ indicator b w = 1 := by
  induction n generalizing b with
  | zero => exact Or.inr rfl
  | succ n ih =>
    by_cases h : w 0 = b
    · simpa only [indicator, if_pos h] using ih (!b) (fun i => w i.succ)
    · simp [indicator, h]

def deletionSum {n : ℕ} (b : Bool) (w : Fin (n+1) → Bool) : ℤ :=
  ∑ j : Fin (n+1), (-1 : ℤ)^(n-j.val) * indicator b (fun i => w (j.succAbove i))

theorem deletion_succ {n : ℕ} (b : Bool) (w : Fin (n+2) → Bool) :
    deletionSum b w = (-1 : ℤ)^(n+1) * indicator b (fun i => w i.succ) +
      (if w 0 = b then deletionSum (!b) (fun i => w i.succ) else 0) := by
  rw [deletionSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.succAbove_zero]
  congr 1
  by_cases h : w 0 = b
  · simp only [if_pos h, deletionSum, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [indicator]
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, h, if_true]
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [indicator]
    simp [h]

/-- All adjacent repetitions cancel in the signed sum over one deleted position. -/
theorem alternating_deletion {n : ℕ} (b : Bool) (w : Fin (n+1) → Bool) :
    deletionSum b w = indicator b w + (-1 : ℤ)^n * indicator (!b) w := by
  induction n generalizing b with
  | zero =>
    rw [deletionSum, Fin.sum_univ_one]
    cases hb : w 0 <;> cases b <;> simp [indicator, hb]
  | succ n ih =>
    rw [deletion_succ, ih]
    have h₁ : indicator b w =
        (if w 0 = b then indicator (!b) (fun i => w i.succ) else 0) := rfl
    have h₂ : indicator (!b) w =
        (if w 0 = !b then indicator b (fun i => w i.succ) else 0) := by
      rw [indicator, Bool.not_not]
    rw [h₁, h₂, Bool.not_not, pow_succ]
    cases w 0 <;> cases b <;> simp

end SignedBallot
