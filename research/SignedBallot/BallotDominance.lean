import AlternatingDeletion
import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

namespace SignedBallot

open scoped BigOperators Classical

noncomputable def bits {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Bool := decide (0 < x i)

def dominates {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ ⦃i j : Fin n⦄, i < j →
  (x i ≤ 0 → 0 < x j → x i + x j ≤ 0) ∧ (0 < x i → x j ≤ 0 → 0 < x i + x j)

/-- Decreasing absolute value; at a tie an entry of negative sign precedes a positive one. -/
def magnitudeOrder {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ ⦃i j : Fin n⦄, i < j →
  |x j| ≤ |x i| ∧ (0 < x i → x j ≤ 0 → |x j| < |x i|)

theorem magnitudeOrder_dominates {n : ℕ} {x : Fin n → ℝ} (h : magnitudeOrder x) :
    dominates x := by
  intro i j hij
  obtain ⟨hle, hlt⟩ := h hij
  constructor
  · intro hi hj
    rw [abs_of_pos hj, abs_of_nonpos hi] at hle
    linarith
  · intro hi hj
    have hd := hlt hi hj
    rw [abs_of_nonpos hj, abs_of_pos hi] at hd
    linarith

theorem dominates_comp {n m : ℕ} {x : Fin n → ℝ} (h : dominates x)
    {f : Fin m → Fin n} (hf : StrictMono f) : dominates (x ∘ f) := by
  intro i j hij
  exact h (hf hij)

theorem indicator_one_succ {n : ℕ} (b : Bool) (w : Fin (n+1) → Bool) :
    indicator b w = 1 ↔ w 0 = b ∧ indicator (!b) (fun i => w i.succ) = 1 := by
  by_cases h : w 0 = b <;> simp [indicator, h]

theorem alternating_totals {n : ℕ} (x : Fin n → ℝ) (hx : dominates x) :
    (indicator false (bits x) = 1 → ∑ i, x i ≤ 0) ∧
    (indicator true (bits x) = 1 → n = 0 ∨ 0 < ∑ i, x i) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [indicator, bits]
  | more n ih _ =>
    let y : Fin n → ℝ := fun i => x i.succ.succ
    have hy : dominates y := by
      intro i j hij
      exact hx ((Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hij)))
    have ⟨hneg, hpos⟩ := ih y hy
    have hpair := hx (show (0 : Fin (n+2)) < (0 : Fin (n+1)).succ from Fin.lt_def.mpr (by simp))
    have hs : (∑ i, x i) = x 0 + x (0 : Fin (n+1)).succ + ∑ i, y i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [y, add_assoc]
    constructor
    · intro ha
      obtain ⟨h0, h1⟩ := (indicator_one_succ _ _).mp ha
      obtain ⟨h1, ht⟩ := (indicator_one_succ _ _).mp h1
      have hz : x 0 ≤ 0 := by simpa [bits] using h0
      have ho : 0 < x (0 : Fin (n+1)).succ := of_decide_eq_true h1
      exact hs ▸ add_nonpos (hpair.1 hz ho) (hneg ht)
    · intro ha
      obtain ⟨h0, h1⟩ := (indicator_one_succ _ _).mp ha
      obtain ⟨h1, ht⟩ := (indicator_one_succ _ _).mp h1
      have hp : 0 < x 0 := by simpa [bits] using h0
      have hn : x (0 : Fin (n+1)).succ ≤ 0 := le_of_not_gt (of_decide_eq_false h1)
      have hy0 : 0 ≤ ∑ i, y i := by
        rcases hpos ht with he | he
        · subst n
          simp
        · exact he.le
      exact Or.inr (hs ▸ add_pos_of_pos_of_nonneg (hpair.2 hp hn) hy0)

end SignedBallot
