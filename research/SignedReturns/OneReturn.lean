import ExcursionParity

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

theorem symmetric_total {n : ℕ} (x : Fin n → ℝ) (hs : symmetric x) : ∑ i, x i = 0 := by
  have he := Equiv.sum_comp (@Fin.revPerm n) x
  change (∑ i : Fin n, x i.rev) = ∑ i, x i at he
  have hp (i : Fin n) : x i.rev = -x i := hs i
  simp only [hp, Finset.sum_neg_distrib] at he
  linarith

theorem primitive_even (q : ℕ) (x : Fin (2*q+2) → ℝ) (hx : StrictMono x) (hs : symmetric x) :
    signedFor properNeg x = (-1 : ℤ)^q := by
  rw [symmetric_primitive x hx hs (symmetric_total x hs)]
  rw [show 2*q+1+1=2*(q+1) by omega, (rev_even_odd (q+1)).1, sign_extremes_even, pow_succ (-1 : ℤ) (2*q), pow_mul,
    pow_succ (-1 : ℤ) q]
  simp

theorem primitive_odd (q : ℕ) (x : Fin (2*q+1) → ℝ) (hx : StrictMono x) (hs : symmetric x) :
    signedFor properNeg x = 1 := by
  rw [symmetric_primitive x hx hs (symmetric_total x hs), (rev_even_odd q).2, sign_extremes_odd, pow_mul]
  simp [← mul_pow]

theorem primitive_missing {n : ℕ} (x : Fin (n+1) → ℝ) (hz : ∑ i, x i = 0)
    (hm : ∃ i, ∀ j, x j ≠ -x i) : signedFor properNeg x = 0 := by
  rw [negative_proper_reciprocity x hz, vanishes_of_missing_opposite, mul_zero]
  · rw [Finset.sum_neg_distrib, hz, neg_zero]
  · obtain ⟨i, hi⟩ := hm
    exact ⟨i, fun j he => hi j (by change -x j = - -x i at he; linarith)⟩

/-- Times at which the sum of the first k positive labels equals k times the mean. -/
noncomputable def lateReturnTimes {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun k => 0 < k.val ∧
    (∑ i : Fin n, if i.val < k.val then ((σ i).val : ℝ)+1 else 0) = (k.val : ℝ)*((n : ℝ)+1)/2

theorem centered_prefix {n : ℕ} (σ : Perm (Fin n)) (k : Fin (n+1)) :
    prefixSum (centered n ∘ σ) k = 2*(∑ i : Fin n, if i.val < k.val then ((σ i).val : ℝ)+1 else 0)
      - ((n : ℝ)+1)*(k.val : ℝ) := by
  rw [← prefix_ones k]
  unfold prefixSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < k.val
  · simp [h, centered]
    ring
  · simp [h]

theorem late_returns_eq {n : ℕ} (σ : Perm (Fin n)) : lateReturnTimes σ = returnTimes (centered n ∘ σ) := by
  ext k
  simp only [lateReturnTimes, returnTimes, Finset.mem_filter, Finset.mem_univ, true_and, centered_prefix]
  apply and_congr_right
  intro _
  rw [mul_comm ((n:ℝ)+1)]
  constructor <;> intro h <;> linarith

noncomputable def lateExactCount (n r : ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin n) =>
    (lateGrowing σ ∧ (lateReturnTimes σ).card = r) ∧ (Perm.sign σ : ℤ) = s)).card

theorem late_exact_signed (n r : ℕ) :
    (lateExactCount n r 1 : ℤ) - lateExactCount n r (-1) =
      signedFor (fun y => legal y ∧ (returnTimes y).card = r) (centered n) := by
  unfold lateExactCount signedFor
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : (lateGrowing σ ∧ (lateReturnTimes σ).card = r) ↔
      legal (centered n ∘ σ) ∧ (returnTimes (centered n ∘ σ)).card = r := by
    rw [late_iff_legal, late_returns_eq]
  by_cases h : lateGrowing σ ∧ (lateReturnTimes σ).card = r
  · rcases Int.units_eq_one_or (Perm.sign σ) with hp | hp <;> simp only [h, he.mp h, hp, true_and,
      if_true, Units.val_one, Units.val_neg] <;> decide
  · simp only [h, mt he.mpr h, false_and, if_false, sub_zero]

theorem late_single_even (q : ℕ) :
    (lateExactCount (2*q+2) 1 1 : ℤ) - lateExactCount (2*q+2) 1 (-1) = (-1 : ℤ)^q := by
  rw [late_exact_signed, one_return_sum _ (symmetric_total _ (centered_symmetric _)),
    primitive_even _ _ (centered_strict _) (centered_symmetric _)]

theorem late_single_odd (q : ℕ) :
    (lateExactCount (2*q+1) 1 1 : ℤ) - lateExactCount (2*q+1) 1 (-1) = 1 := by
  rw [late_exact_signed, one_return_sum _ (symmetric_total _ (centered_symmetric _)),
    primitive_odd _ _ (centered_strict _) (centered_symmetric _)]

end SignedReturns
