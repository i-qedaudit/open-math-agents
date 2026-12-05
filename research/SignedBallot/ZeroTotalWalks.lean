import SymmetricWalks
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex

namespace SignedBallot

open Equiv
open scoped BigOperators Classical

noncomputable def magnitudeSort {n : ℕ} (x : Fin n → ℝ) : Perm (Fin n) :=
  Tuple.sort (fun i => toLex (-|x i|, x i))

theorem magnitudeSort_order {n : ℕ} (x : Fin n → ℝ) : magnitudeOrder (x ∘ magnitudeSort x) := by
  intro i j hij
  have hs := Tuple.monotone_sort (fun i => toLex (-|x i|, x i)) hij.le
  change toLex (-|(x ∘ magnitudeSort x) i|, (x ∘ magnitudeSort x) i) ≤
    toLex (-|(x ∘ magnitudeSort x) j|, (x ∘ magnitudeSort x) j) at hs
  rcases Prod.Lex.toLex_le_toLex.mp hs with hl | ⟨he, hv⟩
  · exact ⟨(neg_lt_neg_iff.mp hl).le, fun _ _ => neg_lt_neg_iff.mp hl⟩
  · exact ⟨le_of_eq (neg_inj.mp he).symm, fun hi hj => False.elim ((hi.trans_le hv).not_ge hj)⟩

/-- The signed count for an arbitrary reference labelling. -/
theorem arbitrary_walk_sum {n : ℕ} (x : Fin n → ℝ) :
    walkSum x = (Perm.sign (magnitudeSort x) : ℤ) *
      indicator false (bits (x ∘ magnitudeSort x)) := by
  have he := walk_classification _ (magnitudeOrder_dominates (magnitudeSort_order x))
  rw [walkSum_relabel] at he
  rw [← he, ← mul_assoc]
  have hu := congrArg (fun a : ℤˣ => (a : ℤ)) (Int.units_mul_self (Perm.sign (magnitudeSort x)))
  simp only [Units.val_mul, Units.val_one] at hu
  rw [hu, one_mul]

theorem alternating_positions {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    indicator b w = 1 ↔ ∀ i, w i = (if Even i.val then b else !b) := by
  induction n generalizing b with
  | zero => simp [indicator]
  | succ n ih =>
    rw [indicator_one_succ, ih]
    constructor
    · rintro ⟨hz, ht⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hz
      · by_cases he : Even j.val <;> simpa [Fin.val_succ, Nat.even_add_one, he] using ht j
    · intro h
      constructor
      · simpa using h 0
      · intro j
        by_cases he : Even j.val <;> simpa [Fin.val_succ, Nat.even_add_one, he] using h j.succ

theorem signed_walk_formula {n : ℕ} (x : Fin n → ℝ) :
    walkSum x = if ∀ i, bits (x ∘ magnitudeSort x) i = (if Even i.val then false else true)
      then (Perm.sign (magnitudeSort x) : ℤ) else 0 := by
  rw [arbitrary_walk_sum]
  have he : indicator false (bits (x ∘ magnitudeSort x)) = 1 ↔
      ∀ i, bits (x ∘ magnitudeSort x) i = (if Even i.val then false else true) :=
    alternating_positions false _
  by_cases h : indicator false (bits (x ∘ magnitudeSort x)) = 1
  · rw [h, mul_one, if_pos (he.mp h)]
  · rcases indicator_values false (bits (x ∘ magnitudeSort x)) with hz | hp
    · rw [hz, mul_zero, if_neg (mt he.mpr h)]
    · exact (h hp).elim

theorem opposite_pairs {n : ℕ} (x : Fin n → ℝ) (hd : dominates x)
    (hz : ∑ i, x i = 0) (ha : indicator false (bits x) = 1) :
    ∀ i, ∃ j, x j = -x i := by
  induction n using Nat.twoStepInduction with
  | zero => intro i; exact Fin.elim0 i
  | one =>
    have hx : x 0 = 0 := by simpa using hz
    intro i
    rw [Subsingleton.elim i 0, hx]
    exact ⟨0, by simp [hx]⟩
  | more n ih _ =>
    let y : Fin n → ℝ := fun i => x i.succ.succ
    have hy : dominates y := by
      intro i j hij
      exact hd (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
    obtain ⟨h0, h1⟩ := (indicator_one_succ _ _).mp ha
    obtain ⟨h1, ht⟩ := (indicator_one_succ _ _).mp h1
    have hneg : x 0 ≤ 0 := by simpa [bits] using h0
    have hpos : 0 < x (0 : Fin (n+1)).succ := of_decide_eq_true h1
    have hp := (hd (show (0 : Fin (n+2)) < (0 : Fin (n+1)).succ from
      Fin.lt_def.mpr (by simp))).1 hneg hpos
    have ht0 := (alternating_totals y hy).1 ht
    have htotal : x 0 + x (0 : Fin (n+1)).succ + ∑ i, y i = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hz
      simpa [y, add_assoc] using hz
    have hpair : x 0 + x (0 : Fin (n+1)).succ = 0 := by linarith
    have htail : ∑ i, y i = 0 := by linarith
    have hc := ih y hy htail ht
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact ⟨(0 : Fin (n+1)).succ, by linarith⟩
    · exact ⟨0, by linarith⟩
    · obtain ⟨k', hk⟩ := hc k
      exact ⟨k'.succ.succ, hk⟩

/-- At total zero, an increment without its opposite forces complete sign cancellation. -/
theorem vanishes_of_missing_opposite {n : ℕ} (x : Fin n → ℝ) (hz : ∑ i, x i = 0)
    (hm : ∃ i, ∀ j, x j ≠ -x i) : walkSum x = 0 := by
  rw [arbitrary_walk_sum]
  rcases indicator_values false (bits (x ∘ magnitudeSort x)) with h | h
  · rw [h, mul_zero]
  · have ht : ∑ i, (x ∘ magnitudeSort x) i = 0 := (Equiv.sum_comp (magnitudeSort x) x).trans hz
    obtain ⟨i, hi⟩ := hm
    obtain ⟨j, hj⟩ := opposite_pairs _ (magnitudeOrder_dominates (magnitudeSort_order x)) ht h
      ((magnitudeSort x).symm i)
    exact ((hi (magnitudeSort x j)) (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj)).elim

theorem mirror_iff_closed {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    symmetric x ↔ ∀ i, ∃ j, x j = -x i := by
  constructor
  · intro hs i
    exact ⟨i.rev, hs i⟩
  · intro hc
    choose f hf using hc
    have hanti : StrictAnti f := by
      intro i j hij
      apply hx.lt_iff_lt.mp
      rw [hf, hf]
      exact neg_lt_neg (hx hij)
    have he := (hanti.comp Fin.rev_strictAnti).eq_id
    intro i
    have hm : f i = i.rev := by simpa only [Function.comp_apply, Fin.rev_rev, id_eq] using congrFun he i.rev
    rw [← hm]
    exact hf i

theorem zero_total_classification {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (hz : ∑ i, x i = 0) :
    walkSum x = if symmetric x then (Perm.sign (extremes n) : ℤ) else 0 := by
  by_cases hs : symmetric x
  · rw [if_pos hs, symmetric_signed_count x hx hs]
  · rw [if_neg hs]
    apply vanishes_of_missing_opposite x hz
    by_contra! hc
    exact hs ((mirror_iff_closed x hx).mpr hc)

end SignedBallot
