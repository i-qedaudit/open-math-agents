import ZeroTotalWalks

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

/-- Alternating sum over labelled permutations satisfying a specified condition on their increments. -/
noncomputable def signedFor {n : ℕ} (P : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) : ℤ :=
  ∑ σ : Perm (Fin n), if P (x ∘ σ) then (Perm.sign σ : ℤ) else 0

theorem signedFor_relabel {n : ℕ} (P : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) (τ : Perm (Fin n)) :
    signedFor P (x ∘ τ) = (Perm.sign τ : ℤ) * signedFor P x := by
  unfold signedFor
  rw [Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ) _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (if P (x ∘ (τ * σ : Perm (Fin n))) then (Perm.sign σ : ℤ) else 0) =
    (Perm.sign τ : ℤ) * (if P (x ∘ (τ * σ : Perm (Fin n))) then (Perm.sign (τ * σ) : ℤ) else 0)
  by_cases h : P (x ∘ (τ * σ : Perm (Fin n)))
  · simp only [h, if_true, map_mul, Units.val_mul, ← mul_assoc]
    have hu := congrArg (fun u : ℤˣ => (u:ℤ)) (Int.units_mul_self (Perm.sign τ))
    simp only [Units.val_mul, Units.val_one] at hu
    rw [hu, one_mul]
  · simp only [h, if_false, mul_zero]

def strictPos {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ k : Fin (n+1), 0 < k.val → 0 < prefixSum y k

def properPos {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ k : Fin n, 0 < k.val → 0 < prefixSum y k.castSucc

theorem properPos_tail {n : ℕ} (y : Fin (n+1) → ℝ) :
    properPos y ↔ strictPos (fun i => y i.castSucc) := by
  unfold properPos strictPos
  simp only [prefix_before_last]

theorem strictPos_last {n : ℕ} (y : Fin (n+1) → ℝ) :
    strictPos y ↔ properPos y ∧ 0 < ∑ i, y i := by
  constructor
  · intro h
    exact ⟨fun k hk => h k.castSucc hk, prefix_full y ▸ h (Fin.last (n+1)) (by simp)⟩
  · rintro ⟨h, ht⟩ k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro _
      rwa [prefix_full]
    · exact h j

theorem positive_last_letter {n : ℕ} (x : Fin (n+1) → ℝ) :
    signedFor properPos x = ∑ j : Fin (n+1), (-1 : ℤ)^(n-j.val) * signedFor strictPos (x ∘ j.succAbove) := by
  rw [signedFor, sum_last]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [signedFor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have he : properPos (x ∘ insertLast j π) ↔ strictPos ((x ∘ j.succAbove) ∘ π) := by
    rw [properPos_tail]
    simp only [Function.comp_apply, insertLast_castSucc]
    rfl
  by_cases h : strictPos ((x ∘ j.succAbove) ∘ π)
  · simp only [if_pos h, if_pos (he.mpr h), sign_insertLast]
  · simp only [if_neg h, if_neg (mt he.mp h), mul_zero]

theorem positive_terminal {n : ℕ} (x : Fin (n+1) → ℝ) :
    signedFor strictPos x = if 0 < ∑ i, x i then signedFor properPos x else 0 := by
  unfold signedFor
  simp only [strictPos_last, Function.comp_apply, Equiv.sum_comp]
  by_cases ht : 0 < ∑ i, x i <;> simp [ht]

theorem strict_classification {n : ℕ} (x : Fin n → ℝ) (hx : dominates x) :
    signedFor strictPos x = indicator true (bits x) := by
  induction n with
  | zero =>
    have h : strictPos x := by intro k hk; omega
    simp [signedFor, indicator, h, Subsingleton.elim (α := Perm (Fin 0)) _ 1]
  | succ n ih =>
    rw [positive_terminal]
    have ha := alternating_totals x hx
    by_cases ht : 0 < ∑ i, x i
    · rw [if_pos ht, positive_last_letter]
      have hv : indicator false (bits x) = 0 :=
        (indicator_values false _).resolve_right fun h => ht.not_ge (ha.1 h)
      calc
        _ = deletionSum true (bits x) := by
          unfold deletionSum
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ih _ (dominates_comp hx (Fin.strictMono_succAbove j))]
          rfl
        _ = _ := by simp [alternating_deletion, hv]
    · rw [if_neg ht]
      rcases indicator_values true (bits x) with h | h
      · exact h.symm
      · rcases ha.2 h with he | hp
        · omega
        · exact (ht hp).elim

theorem ordered_proper_reciprocity {n : ℕ} (x : Fin (n+1) → ℝ) (hx : dominates x)
    (hz : ∑ i, x i = 0) :
    signedFor properPos x = (-1 : ℤ)^n * walkSum x := by
  rw [positive_last_letter, walk_classification x hx]
  have hv : indicator true (bits x) = 0 := by
    apply (indicator_values true _).resolve_right
    intro h
    rcases (alternating_totals x hx).2 h with he | hp
    · omega
    · simp [hz] at hp
  calc
    _ = deletionSum true (bits x) := by
      unfold deletionSum
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [strict_classification _ (dominates_comp hx (Fin.strictMono_succAbove j))]
      rfl
    _ = _ := by simp [alternating_deletion, hv]

/-- Strict positive interior prefixes and weak negative prefixes have a fixed parity ratio. -/
theorem proper_reciprocity {n : ℕ} (x : Fin (n+1) → ℝ) (hz : ∑ i, x i = 0) :
    signedFor properPos x = (-1 : ℤ)^n * walkSum x := by
  let τ := magnitudeSort x
  have hs : ∑ i, (x ∘ τ) i = 0 := (Equiv.sum_comp τ x).trans hz
  have h := ordered_proper_reciprocity (x ∘ τ) (magnitudeOrder_dominates (magnitudeSort_order x)) hs
  rw [signedFor_relabel, walkSum_relabel, mul_left_comm] at h
  have hne : (Perm.sign τ : ℤ) ≠ 0 := Units.ne_zero _
  exact mul_left_cancel₀ hne h

end SignedReturns
