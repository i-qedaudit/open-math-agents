import BallotWalks
import BallotDominance

namespace SignedBallot

open Equiv
open scoped BigOperators Classical

/-- For a dominant ordering, the signed count is exactly the indicator of alternating signs. -/
theorem walk_classification {n : ℕ} (x : Fin n → ℝ) (hx : dominates x) :
    walkSum x = indicator false (bits x) := by
  induction n with
  | zero => exact walk_empty x
  | succ n ih =>
    rw [walk_deletion]
    have ha := alternating_totals x hx
    by_cases ht : ∑ i, x i ≤ 0
    · rw [if_pos ht]
      have hvan : indicator true (bits x) = 0 := by
        rcases indicator_values true (bits x) with h | h
        · exact h
        · rcases ha.2 h with he | hp
          · omega
          · exact False.elim (ht.not_gt hp)
      calc
        (∑ j : Fin (n+1), (-1 : ℤ)^(n-j.val) * walkSum (x ∘ j.succAbove)) =
            deletionSum false (bits x) := by
          unfold deletionSum
          apply Finset.sum_congr rfl
          intro j _
          rw [ih _ (dominates_comp hx (Fin.strictMono_succAbove j))]
          rfl
        _ = indicator false (bits x) := by simp [alternating_deletion, hvan]
    · rw [if_neg ht]
      rcases indicator_values false (bits x) with h | h
      · exact h.symm
      · exact False.elim (ht (ha.1 h))

theorem signed_walk_sum {n : ℕ} (x : Fin n → ℝ) (hx : magnitudeOrder x) :
    (∑ σ : Perm (Fin n), if (∀ k : Fin (n+1),
        (∑ i : Fin n, if i.val < k.val then x (σ i) else 0) ≤ 0)
      then (Perm.sign σ : ℤ) else 0) = indicator false (bits x) :=
  by
    rw [← walk_classification x (magnitudeOrder_dominates hx)]
    unfold walkSum
    apply Finset.sum_congr rfl
    intro σ _
    have he : (∀ k : Fin (n+1), (∑ i : Fin n,
        if i.val < k.val then x (σ i) else 0) ≤ 0) ↔ legal (x ∘ σ) := Iff.rfl
    by_cases h : legal (x ∘ σ)
    · rw [if_pos h, if_pos (he.mpr h)]
    · rw [if_neg h, if_neg (fun hl => h (he.mp hl))]

theorem walkSum_relabel {n : ℕ} (x : Fin n → ℝ) (τ : Perm (Fin n)) :
    walkSum (x ∘ τ) = (Perm.sign τ : ℤ) * walkSum x := by
  unfold walkSum
  rw [Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ) _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (if legal (x ∘ (τ * σ)) then (Perm.sign σ : ℤ) else 0) =
    (Perm.sign τ : ℤ) * (if legal (x ∘ (τ * σ)) then (Perm.sign (τ * σ) : ℤ) else 0)
  by_cases h : legal (x ∘ (τ * σ))
  · simp only [h, if_true, map_mul, Units.val_mul, ← mul_assoc]
    have hu := congrArg (fun a : ℤˣ => (a : ℤ)) (Int.units_mul_self (Perm.sign τ))
    simp only [Units.val_mul, Units.val_one] at hu
    simp [hu]
  · simp only [h, if_false, mul_zero]

end SignedBallot
