import CoprimeIntervals
import PartitionFibers

open Finset

namespace CoprimeParts

/-- Partitions whose number of parts plus a shift is coprime to a specified modulus. -/
noncomputable def shiftedCount (n q t : ℕ) :=
  Fintype.card {p : n.Partition // q.Coprime (t + p.parts.card)}

private theorem fiber_count {n : ℕ} (q t : ℕ) (hn : 0 < n) (b : Base n) :
    (∑ j : Fin (width b), if q.Coprime (t + (member b j).parts.card) then (1 : ℝ) else 0) =
      intervalCount q (t + firstLength b - 1) (width b) := by
  have h := firstLength_pos hn b
  simp only [member_length]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if q.Coprime (t + (firstLength b + j)) then (1 : ℝ) else 0)]
  simp only [intervalCount, Nat.cast_sum, Finset.card_filter]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [show t + firstLength b - 1 + j + 1 = t + (firstLength b + j) by omega]

theorem shifted_bound {n q : ℕ} (t : ℕ) (hn : 0 < n) (hq : 0 < q) :
    |(shiftedCount n q t : ℝ) - q.totient / (q : ℝ) * partitions n| ≤
      Fintype.card (Base n) * sieveError q := by
  classical
  have ha : (shiftedCount n q t : ℝ) =
      ∑ b : Base n, (intervalCount q (t + firstLength b - 1) (width b) : ℝ) := by
    change (Fintype.card {p : n.Partition // q.Coprime (t + p.parts.card)} : ℝ) = _
    rw [Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [← (fiberEquiv n).symm.sum_comp (fun p : n.Partition =>
      if q.Coprime (t + p.parts.card) then (1 : ℝ) else 0), Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => fiber_count q t hn b
  have hp : (partitions n : ℝ) = ∑ b : Base n, (width b : ℝ) := by
    unfold partitions
    rw [Fintype.card_congr (fiberEquiv n), Fintype.card_sigma]
    simp
  rw [ha, hp, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ b : Base n, |(intervalCount q (t + firstLength b - 1) (width b) : ℝ) -
        q.totient / (q : ℝ) * width b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Base n, sieveError q := sum_le_sum fun _ _ => interval_discrepancy _ _ _ hq
    _ = _ := by simp

@[simp] theorem diagonal_count (n : ℕ) : shiftedCount n n 0 = coprimePartitions n := by
  simp [shiftedCount, coprimePartitions]

theorem finite_bound_by_bases {n : ℕ} (hn : 0 < n) :
    |(coprimePartitions n : ℝ) - n.totient / (n : ℝ) * partitions n| ≤
      Fintype.card (Base n) * sieveError n := by
  simpa only [diagonal_count] using shifted_bound 0 hn hn

/-- A finite discrepancy estimate for the OEIS counting function. -/
theorem finite_bound {n : ℕ} (hn : 2 ≤ n) :
    |(coprimePartitions n : ℝ) - n.totient / (n : ℝ) * partitions n| ≤
      ((partitions n - partitions (n - 2) : ℕ) : ℝ) * sieveError n := by
  rw [← count_bases hn]
  exact finite_bound_by_bases (by omega)

end CoprimeParts
