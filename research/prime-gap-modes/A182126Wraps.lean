import FormalConjectures.OEIS.«182126»
import Mathlib

/-! A square-root bound for modular wraparounds in the consecutive-prime gap product. -/

namespace A182126Wraps
open Finset OeisA182126

noncomputable def gapProduct (n : ℕ) : ℕ :=
  (prime (n+2) - prime n) * (prime (n+2) - prime (n+1))

theorem prime_mono : Monotone prime := by
  intro a b hab
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hab 1)

theorem gap_mod {n : ℕ} (hn : 0 < n) :
    a n = gapProduct n % prime (n+2) := by
  let p := prime n
  let r := prime (n+1)
  let q := prime (n+2)
  have hp : p ≤ q := prime_mono (by omega)
  have hr : r ≤ q := prime_mono (by omega)
  have hid : p*r + q*((q-p)+(q-r)) = (q-p)*(q-r)+q*q := by
    zify [hp,hr]
    ring
  simp only [a, if_neg hn.ne', gapProduct]
  change p*r % q = ((q-p)*(q-r)) % q
  rw [← Nat.add_mul_mod_self_left (p*r) q ((q-p)+(q-r)), hid, Nat.add_mul_mod_self_left]

theorem local_sqrt_step {p r q : ℕ} (hpr : p ≤ r) (hrq : r ≤ q) (hq : 0 < q)
    (hw : q ≤ (q-p)*(q-r)) :
    1 ≤ 2*(Real.sqrt q - Real.sqrt p) := by
  have hpq := hpr.trans hrq
  have hgap : q-r ≤ q-p := Nat.sub_le_sub_left hpr q
  have hs : q ≤ (q-p)^2 := by
    simpa [pow_two] using hw.trans (Nat.mul_le_mul_left (q-p) hgap)
  have hsreal : (q:ℝ) ≤ ((q-p:ℕ):ℝ)^2 := by exact_mod_cast hs
  rw [Nat.cast_sub hpq] at hsreal
  have hnonneg : 0 ≤ (q:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast hpq)
  have hsq : Real.sqrt q ≤ (q:ℝ)-p := (Real.sqrt_le_left hnonneg).2 hsreal
  have hp := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have hq' := Real.sq_sqrt (show 0 ≤ (q:ℝ) by positivity)
  have mono := Real.sqrt_le_sqrt (show (p:ℝ) ≤ q by exact_mod_cast hpq)
  have hpos : 0 < Real.sqrt (q:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
  by_contra! hbad
  have hmul := mul_lt_mul_of_pos_right hbad hpos
  nlinarith [sq_nonneg (Real.sqrt (q:ℝ)-Real.sqrt (p:ℝ))]

/-- Exact two-step telescoping, with both endpoints retained. -/
theorem telescoping (s : ℕ → ℝ) (x : ℕ) :
    ∑ n ∈ range x, (s (n+3) - s (n+1)) =
      s (x+1) + s (x+2) - s 1 - s 2 := by
  induction x with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.add_assoc]
    ring

noncomputable def wraps (x : ℕ) : Finset ℕ :=
  (range x).filter (fun i => prime (i+3) ≤ gapProduct (i+1))

/-- No eventual gap estimate is assumed. -/
theorem rare_wraps (x : ℕ) :
    ((wraps x).card : ℝ) ≤ 4*Real.sqrt (prime (x+2)) := by
  let s := fun n => Real.sqrt (prime n : ℝ)
  have mono : Monotone s := by
    intro i j hij
    exact Real.sqrt_le_sqrt (by exact_mod_cast prime_mono hij)
  have localBound (i : ℕ) (hi : i ∈ wraps x) : (1:ℝ) ≤ 2*(s (i+3)-s (i+1)) := by
    have h := (mem_filter.mp hi).2
    have hq : 0 < prime (i+3) := (Nat.prime_nth_prime ((i+3)-1)).pos
    exact local_sqrt_step (prime_mono (show i+1 ≤ i+2 by omega))
      (prime_mono (show i+2 ≤ i+3 by omega)) hq h
  have hsum : ((wraps x).card : ℝ) ≤ ∑ i ∈ wraps x, 2*(s (i+3)-s (i+1)) := by
    simpa using (sum_le_sum (s := wraps x) localBound)
  have hsub : wraps x ⊆ range x := filter_subset _ _
  have hall := hsum.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (mono (by omega : i+1 ≤ i+3)))))
  rw [← mul_sum, telescoping] at hall
  have h1 : 0 ≤ s 1 := Real.sqrt_nonneg _
  have h2 : 0 ≤ s 2 := Real.sqrt_nonneg _
  have hlast := mono (show x+1 ≤ x+2 by omega)
  change ((wraps x).card : ℝ) ≤ 4*s (x+2)
  linarith

end A182126Wraps
