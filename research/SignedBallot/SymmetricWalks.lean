import SignedClassification
import ExtremalOrder
import Mathlib.Data.Fin.Rev

namespace SignedBallot

open Equiv
open scoped BigOperators Classical

def symmetric {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ i, x i.rev = -x i

def interior {n : ℕ} (x : Fin (n+2) → ℝ) (i : Fin n) : ℝ := x i.succ.castSucc

theorem symmetric_interior {n : ℕ} {x : Fin (n+2) → ℝ} (hs : symmetric x) :
    symmetric (interior x) := by
  intro i
  have hr : i.rev.succ.castSucc = i.succ.castSucc.rev := by
    apply Fin.ext
    simp [Fin.rev]
    omega
  simpa only [interior, hr] using hs i.succ.castSucc

theorem magnitude_cons {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (hy : magnitudeOrder y)
    (hp : ∀ i, |y i| ≤ |a| ∧ (0 < a → y i ≤ 0 → |y i| < |a|)) :
    magnitudeOrder (Fin.cons a y) := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      exact (lt_irrefl _ h).elim
    · intro _
      simpa using hp j
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      exact (not_lt_of_ge (Fin.zero_le _) h).elim
    · intro h
      simpa using hy (Fin.succ_lt_succ_iff.mp h)

theorem ordered_extremes {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (hs : symmetric x) :
    magnitudeOrder (x ∘ extremes n) ∧ indicator false (bits (x ∘ extremes n)) = 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    constructor
    · intro i
      exact Fin.elim0 i
    · rfl
  | one =>
    have h : x 0 = 0 := by
      have hz := hs 0
      rw [Subsingleton.elim (0 : Fin 1).rev 0] at hz
      linarith
    constructor
    · intro i j hij
      exact (lt_irrefl _ (Subsingleton.elim i j ▸ hij)).elim
    · simp [indicator, bits, extremes, h]
  | more n ih _ =>
    let y := interior x
    have hy : StrictMono y := by
      intro i j hij
      exact hx (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
    obtain ⟨hm, ha⟩ := ih y hy (symmetric_interior hs)
    let a := x (Fin.last (n+1))
    have hx0 : x 0 = -a := by simpa [a] using hs (Fin.last (n+1))
    have hx01 := hx (show (0 : Fin (n+2)) < Fin.last (n+1) from Fin.lt_def.mpr (by simp))
    have hp : 0 < a := by change x 0 < a at hx01; linarith
    have hb (i : Fin n) : |(y ∘ extremes n) i| < a := by
      apply abs_lt.mpr
      have hlow := hx (show (0 : Fin (n+2)) < (extremes n i).succ.castSucc from
        Fin.lt_def.mpr (by simp))
      have hhigh := hx (Fin.castSucc_lt_last (extremes n i).succ)
      rw [hx0] at hlow
      exact ⟨hlow, hhigh⟩
    have he : x ∘ extremes (n+2) = Fin.cons (-a) (Fin.cons a (y ∘ extremes n)) := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simpa [extremes_zero] using hx0
      · simp only [Function.comp_apply, extremes_one, Fin.cons_succ, Fin.cons_zero, a]
      · simp only [Function.comp_apply, extremes_tail, Fin.cons_succ, y, interior]
    rw [he]
    constructor
    · have htail : magnitudeOrder (Fin.cons a (y ∘ extremes n)) := by
        apply magnitude_cons _ _ hm
        intro i
        rw [abs_of_pos hp]
        exact ⟨(hb i).le, fun _ _ => hb i⟩
      apply magnitude_cons _ _ htail
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [abs_of_pos hp, not_lt_of_ge hp.le]
      · simp only [Fin.cons_succ, abs_neg, abs_of_pos hp]
        exact ⟨(hb j).le, fun _ _ => hb j⟩
    · rw [indicator_one_succ, indicator_one_succ]
      change indicator false (fun i => decide (0 < y (extremes n i))) = 1 at ha
      simpa [bits, hp, not_lt_of_ge hp.le] using ha

theorem symmetric_signed_count {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (hs : symmetric x) :
    walkSum x = (Perm.sign (extremes n) : ℤ) := by
  obtain ⟨hm, ha⟩ := ordered_extremes x hx hs
  have hc := walk_classification _ (magnitudeOrder_dominates hm)
  rw [ha, walkSum_relabel] at hc
  have hunit := congrArg (fun a : ℤˣ => (a : ℤ)) (Int.units_mul_self (Perm.sign (extremes n)))
  simp only [Units.val_mul, Units.val_one] at hunit
  calc
    walkSum x = ((Perm.sign (extremes n) : ℤ) * (Perm.sign (extremes n) : ℤ)) * walkSum x := by rw [hunit, one_mul]
    _ = (Perm.sign (extremes n) : ℤ) := by rw [mul_assoc, hc, mul_one]

theorem symmetric_even_count (q : ℕ) (x : Fin (2*q) → ℝ) (hx : StrictMono x) (hs : symmetric x) :
    walkSum x = 1 := (symmetric_signed_count x hx hs).trans (sign_extremes_even q)

theorem symmetric_odd_count (q : ℕ) (x : Fin (2*q+1) → ℝ) (hx : StrictMono x) (hs : symmetric x) :
    walkSum x = (-1 : ℤ)^q := (symmetric_signed_count x hx hs).trans (sign_extremes_odd q)

end SignedBallot
