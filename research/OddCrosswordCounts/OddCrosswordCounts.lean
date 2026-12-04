import OddGridFamilies
import OddStrata
import OddFiveKernel

/-! The number of labeled grids themselves, for every odd side 2m+1 and minimum entry length m. -/
namespace OddCrosswordCounts
open Finset OddGridGeometry OddGridFamilies OddGridTrims OddStrata OddGridArithmetic OddCenterCount

/-- A puzzle occupies the integer square [-m,m] × [-m,m]. -/
abbrev Puzzles (m : ℕ) := {g : Board // Rules m g}

theorem finite {m : ℕ} (hm : 2 ≤ m) : Finite (Puzzles m) :=
  Finite.of_equiv _ (puzzleCases hm).symm

noncomputable def white (m u v : ℕ) : ℤ := Nat.card (WhiteFamily m u v)

theorem partition {m : ℕ} (hm : 2 ≤ m) :
    (Nat.card (Puzzles m) : ℤ) = (basePairs m-4) +
      ∑ u ∈ range (maxTrim m+1), ∑ v ∈ range (maxTrim m+1), white m u v := by
  rw [Nat.card_congr (puzzleCases hm)]
  unfold Cases
  rw [Nat.card_sum, Nat.card_sigma]
  simp_rw [Nat.card_sigma]
  push_cast
  rw [black_axes hm]
  congr 1
  unfold Trim
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem split_square (k : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range (k+1),∑ j ∈ range (k+1),f i j) =
    f 0 0 + (∑ i ∈ range k,f (i+1) 0) + (∑ j ∈ range k,f 0 (j+1)) +
    (∑ i ∈ range k,∑ j ∈ range k,f (i+1) (j+1)) := by
  rw [sum_range_succ']
  simp_rw [sum_range_succ' (fun j => f _ j)]
  rw [sum_add_distrib]
  ring

theorem reverse_range {m t k : ℕ} (span : t+k=m) (f : ℕ → ℤ) :
    (∑ i ∈ range k, f (m-(i+1))) = ∑ j ∈ Ico t m, f j := by
  apply sum_bij (fun i _ => m-(i+1))
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i hi j hj he
    simp only [mem_range] at hi hj
    omega
  · intro j hj
    have b := mem_Ico.mp hj
    exact ⟨m-1-j,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem odd_sum (k : ℕ) : (∑ i ∈ range k,(2*(i:ℤ)+1)) = (k:ℤ)^2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

theorem single_terms {m t k : ℕ} (pos : 0 < m) (span : t+k=m) :
    (∑ i ∈ range k,white m (i+1) 0) =
      2*(∑ j ∈ Ico t m,paths m j)+(k:ℤ)^2 := by
  calc
    _ = ∑ i ∈ range k,(2*paths m (m-(i+1))+(2*(i:ℤ)+1)) := by
      apply sum_congr rfl
      intro i hi
      have small := mem_range.mp hi
      rw [white,row_trim_count pos (by omega) (by omega)]
      push_cast
      ring
    _ = _ := by rw [sum_add_distrib,← mul_sum,reverse_range span,odd_sum]

theorem column_terms {m t k : ℕ} (pos : 0 < m) (span : t+k=m) :
    (∑ i ∈ range k,white m 0 (i+1)) =
      2*(∑ j ∈ Ico t m,paths m j)+(k:ℤ)^2 := by
  rw [← single_terms pos span]
  apply sum_congr rfl
  intro i hi
  have small := mem_range.mp hi
  rw [white,white,row_trim_count pos (by omega) (by omega),col_trim_count pos (by omega) (by omega)]

theorem double_terms {m t k : ℕ} (pos : 0 < m) (span : t+k=m) :
    (∑ i ∈ range k,∑ j ∈ range k,white m (i+1) (j+1)) =
      (k:ℤ)^2 + 2*(∑ i ∈ Ico t m,∑ j ∈ Ico t m,paths i j) := by
  have inside (i : ℕ) :
      (∑ j ∈ range k,white m (i+1) (j+1)) =
      k + 2*(∑ j ∈ Ico t m,paths (m-(i+1)) j) := by
    simp_rw [white, double_trim_count pos (Nat.succ_pos _) (Nat.succ_pos _)]
    rw [sum_add_distrib, ← mul_sum,reverse_range span]
    simp
  simp_rw [inside]
  rw [sum_add_distrib, ← mul_sum,reverse_range span (fun i => ∑ j ∈ Ico t m, paths i j)]
  simp [sq]

/-- Closed formula for the first odd family beyond the half-length threshold. -/
theorem exact_count {m : ℕ} (hm : 2 ≤ m) :
    (Nat.card (Puzzles m) : ℤ) = closed m := by
  let k := maxTrim m
  let t := m/2
  have span : t+k=m := by dsimp [k,t,maxTrim]; omega
  have pos : 0 < m := by omega
  rw [partition hm,split_square]
  change basePairs m-4 + (white m 0 0 + (∑ i ∈ range k,white m (i+1) 0) +
    (∑ j ∈ range k,white m 0 (j+1)) +
    (∑ i ∈ range k,∑ j ∈ range k,white m (i+1) (j+1))) = _
  rw [single_terms pos span,column_terms pos span,double_terms pos span,white,no_trim_count pos,← closed_form]
  change _ = 2*basePairs m - 4 + 4*(∑ j ∈ Ico t m,paths m j) +
    2*(∑ i ∈ Ico t m,∑ j ∈ Ico t m,paths i j) + 3*(k:ℤ)^2
  ring

/-- An equality over naturals without subtraction, in terms of actual admissible boards. -/
theorem counting_identity {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (Puzzles m) + 4*(m+m/2+1).choose (m+1) + 4 =
    4*(m+1)*(2*m).choose m + 2*(2*(m/2)).choose (m/2) + 3*(m-m/2)^2 := by
  have h := exact_count hm
  unfold closed paths at h
  rw [← two_mul m,← two_mul (m/2)] at h
  zify
  linarith only [h]

theorem five_by_five : Nat.card (Puzzles 2)=59 := by
  have h := counting_identity (m:=2) (by decide)
  norm_num [Nat.choose] at h
  omega

theorem nine_by_nine : Nat.card (Puzzles 4)=1336 := by
  have h := counting_identity (m:=4) (by decide)
  norm_num [Nat.choose] at h
  omega

theorem agrees_with_bit_count : Nat.card (Puzzles 2) = OddFiveKernel.puzzleCount :=
  five_by_five.trans OddFiveKernel.five_by_five.symm

end OddCrosswordCounts
