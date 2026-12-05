import SymmetricWalks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace SignedBallot

open Equiv
open scoped BigOperators Classical

def centered (n : ℕ) (i : Fin n) : ℝ := 2*(i.val:ℝ) + 1 - n

theorem centered_strict (n : ℕ) : StrictMono (centered n) := by
  intro i j hij
  have h : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  unfold centered
  linarith

theorem centered_symmetric (n : ℕ) : symmetric (centered n) := by
  intro i
  have hn : i.rev.val + i.val + 1 = n := by
    change n - (i.val + 1) + i.val + 1 = n
    omega
  have hr : (i.rev.val : ℝ) + i.val + 1 = n := by exact_mod_cast hn
  unfold centered
  linarith

theorem prefix_ones {n : ℕ} (k : Fin (n+1)) :
    prefixSum (fun _ : Fin n => 1) k = (k.val : ℝ) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [prefix_full]
      simp
    · rw [prefix_before_last]
      exact ih j

def lateGrowing {n : ℕ} (σ : Perm (Fin n)) : Prop := ∀ k : Fin (n+1),
  (∑ i : Fin n, if i.val < k.val then ((σ i).val : ℝ) + 1 else 0) ≤
  (k.val : ℝ) * ((n : ℝ) + 1) / 2

theorem late_iff_legal {n : ℕ} (σ : Perm (Fin n)) :
    lateGrowing σ ↔ legal (centered n ∘ σ) := by
  have he (k : Fin (n+1)) : prefixSum (centered n ∘ σ) k =
      2 * prefixSum (fun i => ((σ i).val : ℝ) + 1) k -
        ((n : ℝ) + 1) * (k.val : ℝ) := by
    rw [← prefix_ones k]
    unfold prefixSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < k.val
    · simp [h, centered]
      ring
    · simp [h]
  apply forall_congr'
  intro k
  rw [he]
  change _ ≤ _ ↔ 2 * (∑ i : Fin n, if i.val < k.val then ((σ i).val : ℝ) + 1 else 0) - _ ≤ 0
  rw [mul_comm ((n : ℝ)+1)]
  constructor <;> intro h <;> linarith

noncomputable def lateCount (n : ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin n) => lateGrowing σ ∧ (Perm.sign σ : ℤ) = s)).card

theorem signed_late_count (n : ℕ) :
    (lateCount n 1 : ℤ) - (lateCount n (-1) : ℤ) = walkSum (centered n) := by
  unfold lateCount walkSum
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : lateGrowing σ
  · have hc := (late_iff_legal σ).mp h
    rcases Int.units_eq_one_or (Perm.sign σ) with hp | hp <;> simp [h, hc, hp]
  · have hc := mt (late_iff_legal σ).mpr h
    simp [h, hc]

/-- For even size there is one more even late-growing permutation than odd. -/
theorem even_late_growing (q : ℕ) :
    (lateCount (2*q) 1 : ℤ) - (lateCount (2*q) (-1) : ℤ) = 1 := by
  rw [signed_late_count, symmetric_even_count _ _ (centered_strict _) (centered_symmetric _)]

/-- In odd size the parity excess changes sign with each additional pair of labels. -/
theorem odd_late_growing (q : ℕ) :
    (lateCount (2*q+1) 1 : ℤ) - (lateCount (2*q+1) (-1) : ℤ) = (-1 : ℤ)^q := by
  rw [signed_late_count, symmetric_odd_count _ _ (centered_strict _) (centered_symmetric _)]

/-- Total number of late-growing permutations, OEIS A147681. -/
noncomputable def lateTotal (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Perm (Fin n) => lateGrowing σ)).card

theorem total_by_sign (n : ℕ) : lateTotal n = lateCount n 1 + lateCount n (-1) := by
  unfold lateTotal lateCount
  calc
    _ = ∑ σ : Perm (Fin n), (if lateGrowing σ then (1:ℕ) else 0) := by simp
    _ = ∑ σ : Perm (Fin n), ((if lateGrowing σ ∧ (Perm.sign σ : ℤ) = 1 then (1:ℕ) else 0) +
          (if lateGrowing σ ∧ (Perm.sign σ : ℤ) = -1 then (1:ℕ) else 0)) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : lateGrowing σ
      · rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [h, hs]
      · simp [h]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem late_total_odd (n : ℕ) : Odd (lateTotal n) := by
  have h := signed_late_count n
  rw [symmetric_signed_count _ (centered_strict _) (centered_symmetric _)] at h
  rw [total_by_sign]
  rcases Int.units_eq_one_or (Perm.sign (extremes n)) with hs | hs
  · rw [hs, Units.val_one] at h
    exact ⟨lateCount n (-1), by omega⟩
  · rw [hs, Units.val_neg, Units.val_one] at h
    exact ⟨lateCount n 1, by omega⟩

end SignedBallot
