import OMAReductions.R_oeis_a290268_R1

-- Problem: oeis-a290268.R1.H2
-- Credit: @i-qedaudit
/-!
# Positivity on the x⁻¹ boundary in the derivatives of x^(x²)

The prior finite-difference identity and support count are by @balacccpbule-ux
in upstream PR 180486. Its exact prerequisite is Git blob
3eaad46aa7c6124bb4ff584a6060787b6e5d314b. See the submitted reduction at
https://github.com/balacccpbule-ux/left-to-solve-research/blob/27c00dad4f614e35b252035eb60c62624922e3ea/reductions/oeis-a290268.R1.lean .

Vladimir Reshetnikov and the ProveIt contributors previously established bulk
positivity on paper in their derivative-term-count report, Part 3, Theorem 3.7,
and treated the first two deficits in Theorems 3.16 and 3.17.
See https://github.com/VladimirReshetnikov/ProveIt/tree/main/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/power-tower-derivative-term-counts .

This formal proof factors a step-two difference of a falling factorial. Its
remaining polynomial satisfies a three-term recurrence with nonnegative
coefficients at the boundary. The product has a strictly positive coefficient
at every logarithmic deficit D ≥ 1. The full derivative-term count still
depends on nonvanishing in the remaining negative powers of x.
-/

namespace DerivativeBoundary
open Polynomial
abbrev P := ℚ[X]

/-- The sum over all interleavings of a descending product starting at `a`
and an ascending product starting at `b`. -/
noncomputable def mix : ℕ → P → P → P
  | 0, _, _ => 1
  | n + 1, a, b => a * mix n (a - 1) b + b * mix n a (b + 1)

theorem mix_one (a b : P) : mix 1 a b = a + b := by simp [mix]

theorem mix_shift_down (n : ℕ) (a b : P) :
    mix (n+1) (a+1) b = mix (n+1) a b + (n+1 : ℕ) * mix n a b := by
  induction n generalizing a b with
  | zero => simp [mix]; ring
  | succ n ih =>
    have h₁ := ih (a-1) b
    have h₂ := ih a (b+1)
    simp only [sub_add_cancel] at h₁
    change (a+1) * mix (n+1) (a+1-1) b + b * mix (n+1) (a+1) (b+1) =
      (a * mix (n+1) (a-1) b + b * mix (n+1) a (b+1)) +
        ((n+1+1 : ℕ) : P) * mix (n+1) a b
    rw [add_sub_cancel_right]
    have h₃ := (show mix (n+1) a b = _ from rfl :
      mix (n+1) a b = a * mix n (a-1) b + b * mix n a (b+1))
    push_cast at h₁ h₂ ⊢
    linear_combination a * h₁ + b * h₂ - (n+1 : P) * h₃

theorem mix_shift_up (n : ℕ) (a b : P) :
    mix (n+1) a (b+1) = mix (n+1) a b + (n+1 : ℕ) * mix n a (b+1) := by
  induction n generalizing a b with
  | zero => simp [mix]; ring
  | succ n ih =>
    have h₁ := ih (a-1) b
    have h₂ := ih a (b+1)
    change a * mix (n+1) (a-1) (b+1) + (b+1) * mix (n+1) a (b+1+1) =
      (a * mix (n+1) (a-1) b + b * mix (n+1) a (b+1)) +
        ((n+1+1 : ℕ) : P) * mix (n+1) a (b+1)
    have h₃ := (show mix (n+1) a (b+1) = _ from rfl :
      mix (n+1) a (b+1) = a * mix n (a-1) (b+1) + (b+1) * mix n a (b+1+1))
    push_cast at h₁ h₂ ⊢
    linear_combination a * h₁ + (b+1) * h₂ - (n+1 : P) * h₃

theorem mix_recurrence (n : ℕ) (a b : P) :
    mix (n+2) a b = (a+b) * mix (n+1) a b +
      (n+1 : ℕ) * (b-a+n) * mix n a b := by
  have h₁ := mix_shift_down n (a-1) b
  have h₂ := mix_shift_up n a b
  simp only [sub_add_cancel] at h₁
  have hs : b * mix n a (b+1) - a * mix n (a-1) b =
      (b-a+n) * mix n a b := by
    cases n with
    | zero => simp [mix]
    | succ t =>
      have u := mix_shift_down t (a-1) b
      have v := mix_shift_up t a b
      simp only [sub_add_cancel] at u
      have w := (show mix (t+1) a b = _ from rfl :
        mix (t+1) a b = a * mix t (a-1) b + b * mix t a (b+1))
      push_cast at u v ⊢
      linear_combination a * u + b * v - (t+1 : P) * w
  change a * mix (n+1) (a-1) b + b * mix (n+1) a (b+1) = _
  linear_combination -a * h₁ + b * h₂ + ((n+1 : ℕ) : P) * hs

end DerivativeBoundary

namespace DerivativeBoundary
open Polynomial Finset
open scoped fwdDiff

noncomputable def falling (n : ℕ) (z : P) : P := ∏ i ∈ range n, (z - C (i : ℚ))

theorem falling_zero (z : P) : falling 0 z = 1 := by simp [falling]

theorem falling_succ (n : ℕ) (z : P) :
    falling (n+1) z = (z - (n : P)) * falling n z := by
  simp [falling, prod_range_succ, mul_comm]

theorem falling_shift (n : ℕ) (z : P) :
    falling (n+1) (z+1) = (z+1) * falling n z := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling_succ (n+1), ih, falling_succ]
    push_cast
    ring

theorem falling_one_diff (n : ℕ) (z : P) :
    falling (n+1) (z+1) - falling (n+1) z = (n+1 : ℕ) * falling n z := by
  rw [falling_shift, falling_succ]
  push_cast
  ring

theorem falling_two_diff (n : ℕ) :
    fwdDiff (2:P) (falling (n+1)) =
      fun z : P => ((n+1 : ℕ) : P) * (falling n (z+1) + falling n z) := by
  funext z
  change falling (n+1) (z+2) - falling (n+1) z = _
  rw [show z+2 = z+1+1 by ring]
  linear_combination falling_one_diff n (z+1) + falling_one_diff n z

theorem iter_shift_sum (k : ℕ) (s : P) (f : P → P) (z : P) :
    (fwdDiff (2:P))^[k] (fun t => s * (f (t+1) + f t)) z =
      s * ((fwdDiff (2:P))^[k] f (z+1) + (fwdDiff (2:P))^[k] f z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    rw [ih (z+2), ih z]
    rw [show z+2+1=z+1+2 by ring]
    ring

def scale : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k+1, m => ((2*(k+1)+m : ℕ) : ℚ) * scale k (m+1)

theorem scale_pos (k m : ℕ) : 0 < scale k m := by
  induction k generalizing m with
  | zero => simp [scale]
  | succ k ih =>
    change 0 < ((2*(k+1)+m : ℕ) : ℚ) * scale k (m+1)
    exact mul_pos (by positivity) (ih _)

theorem falling_factor (k m : ℕ) (z : P) :
    (fwdDiff (2:P))^[k] (falling (2*k+m)) z =
      C (scale k m) * falling m z * mix k (z-(m:P)) (z+1) := by
  induction k generalizing m z with
  | zero => simp [scale, mix]
  | succ k ih =>
    have hn : 2*(k+1)+m = (2*k+(m+1))+1 := by omega
    rw [hn, Function.iterate_succ_apply, falling_two_diff, iter_shift_sum, ih, ih]
    rw [falling_shift, falling_succ, mix]
    have ha : z+1 - ((m+1 : ℕ) : P) = z-(m:P) := by push_cast; ring
    have hb : z - ((m+1 : ℕ) : P) = z-(m:P)-1 := by push_cast; ring
    rw [ha,hb]
    simp only [scale, map_mul, map_natCast]
    push_cast
    ring

end DerivativeBoundary

namespace DerivativeBoundary
open Polynomial Finset

def NonnegCoeffs (f : P) : Prop := ∀ i, 0 ≤ f.coeff i

theorem nc_C {v : ℚ} (hv : 0 ≤ v) : NonnegCoeffs (C v) := by
  intro i
  rw [coeff_C]
  split <;> positivity

theorem nc_X : NonnegCoeffs (X : P) := by
  intro i
  rw [coeff_X]
  split <;> positivity

theorem nc_add {f g : P} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f+g) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hf _) (hg _)

theorem nc_mul {f g : P} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f*g) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg (fun p _ => mul_nonneg (hf _) (hg _))

theorem one_term {f g : P} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) (i j : ℕ) :
    f.coeff i * g.coeff j ≤ (f*g).coeff (i+j) := by
  rw [coeff_mul]
  exact single_le_sum (f := fun p : ℕ × ℕ => f.coeff p.1 * g.coeff p.2)
    (fun p _ => mul_nonneg (hf _) (hg _)) (a := (i,j)) (mem_antidiagonal.mpr rfl)

noncomputable def boundaryMix (k h : ℕ) := mix k (X-1) (X+C (h:ℚ)+1)

theorem bm_step (k h : ℕ) :
    boundaryMix (k+2) h = (X+X+C (h:ℚ)) * boundaryMix (k+1) h +
      C ((k+1 : ℚ)*(h+2+k)) * boundaryMix k h := by
  unfold boundaryMix
  rw [mix_recurrence]
  simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
  push_cast
  ring

theorem bm_pos (k h : ℕ) (hh : 0 < h) :
    NonnegCoeffs (boundaryMix k h) ∧ 0 < (boundaryMix k h).coeff 0 := by
  have hs : 0 < (h : ℚ) := by exact_mod_cast hh
  have hn : NonnegCoeffs (X+X+C (h:ℚ)) := nc_add (nc_add nc_X nc_X) (nc_C hs.le)
  induction k using Nat.twoStepInduction with
  | zero =>
    change NonnegCoeffs 1 ∧ 0 < (1:P).coeff 0
    exact ⟨by simpa using (nc_C (show 0 ≤ (1:ℚ) by norm_num)), by simp⟩
  | one =>
    have h₁ : boundaryMix 1 h = X+X+C (h:ℚ) := by
      rw [boundaryMix, mix_one]; ring
    rw [h₁]
    exact ⟨hn, by simpa using hs⟩
  | more k hk hk₁ =>
    rw [bm_step]
    have hv : 0 ≤ (k+1:ℚ)*(h+2+k) := by positivity
    refine ⟨nc_add (nc_mul hn hk₁.1) (nc_mul (nc_C hv) hk.1), ?_⟩
    rw [coeff_add, mul_coeff_zero, coeff_C_mul]
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg hv (hk.1 _))
    exact mul_pos (by simpa using hs) hk₁.2

noncomputable def boundaryFall (h : ℕ) : P := falling (h+1) (X+C (h:ℚ))

theorem bf_step (h : ℕ) :
    boundaryFall (h+1) = (X+C ((h:ℚ)+1)) * boundaryFall h := by
  unfold boundaryFall
  simp only [Nat.cast_succ, map_add, map_one]
  rw [← add_assoc, falling_shift]

theorem bf_nc (h : ℕ) : NonnegCoeffs (boundaryFall h) := by
  induction h with
  | zero => simpa [boundaryFall, falling] using nc_X
  | succ h ih =>
    rw [bf_step]
    exact nc_mul (nc_add nc_X (nc_C (by positivity))) ih

theorem bf_pos (h d : ℕ) (hd : 0 < d) (hh : d ≤ h+1) :
    0 < (boundaryFall h).coeff d := by
  induction h generalizing d with
  | zero =>
    have : d = 1 := by omega
    subst d
    simp [boundaryFall, falling]
  | succ h ih =>
    rw [bf_step, add_mul, coeff_add, coeff_C_mul]
    by_cases hu : d ≤ h+1
    · apply add_pos_of_nonneg_of_pos ((nc_mul nc_X (bf_nc h)) _) (mul_pos (by positivity) (ih _ hd hu))
    · have he : d = (h+1)+1 := by omega
      rw [he, coeff_X_mul]
      exact add_pos_of_pos_of_nonneg (ih _ (by omega) (by omega)) (mul_nonneg (by positivity) (bf_nc h _))

end DerivativeBoundary

namespace DerivativeBoundary
open Polynomial Finset
open scoped fwdDiff

theorem transfer_coeff (k D : ℕ) (F : P → P) (x : ℚ) :
    (fwdDiff (2:ℚ))^[k] (fun z => (F (C z+X)).coeff D) x =
      ((fwdDiff (2:P))^[k] F (C x+X)).coeff D := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, coeff_sub]
    rw [ih, ih]
    have he : C (x+2) + X = C x + X + (2:P) := by
      simp only [map_add, map_ofNat]; ring
    rw [he]

theorem compose_falling (n : ℕ) (z : P) :
    (∏ i ∈ range n, (X - C (i:ℚ))).comp z = falling n z := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [prod_range_succ, mul_comp, ih, sub_comp, X_comp, C_comp, falling_succ]
    simp [mul_comm]

end DerivativeBoundary

namespace DerivativeBoundary
open Polynomial Finset OMA.S_oeis_a290268
open scoped fwdDiff

theorem coefficient_factor (k D m : ℕ) :
    (k.factorial : ℚ) *
        (c (2*k+m) (2*((k:ℤ)+D)-(2*k+m:ℕ)) k : ℚ) =
      (C (scale k m) * falling m (C (2*(D:ℚ))+X) *
        mix k (C (2*(D:ℚ))+X-(m:P)) (C (2*(D:ℚ))+X+1)).coeff D := by
  rw [A290268Kernel.falling_difference_identity]
  simp only [compose_falling, transfer_coeff, falling_factor]

theorem boundary_coeff_pos (k D : ℕ) (hd : 0 < D) :
    0 < c (2*k+(2*D+1)) (-1) k := by
  have he := coefficient_factor k D (2*D+1)
  have hi : 2*((k:ℤ)+D) - ((2*k+(2*D+1):ℕ):ℤ) = -1 := by push_cast; ring
  rw [hi] at he
  have h₁ : C (2*(D:ℚ)) + X = X+C ((2*D:ℕ):ℚ) := by push_cast; ring
  have h₂ : C (2*(D:ℚ))+X-((2*D+1:ℕ):P) = X-1 := by
    simp only [map_mul, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]; ring
  rw [h₂, h₁] at he
  change _ = (C (scale k (2*D+1)) * boundaryFall (2*D) * boundaryMix k (2*D)).coeff D at he
  rw [mul_assoc, coeff_C_mul] at he
  obtain ⟨hg,hg₀⟩ := bm_pos k (2*D) (by omega)
  have hf := bf_pos (2*D) D hd (by omega)
  have hp := one_term (bf_nc (2*D)) hg D 0
  rw [Nat.add_zero] at hp
  have hpos := (mul_pos hf hg₀).trans_le hp
  have hm := (he ▸ mul_pos (scale_pos k (2*D+1)) hpos :
    0 < (k.factorial : ℚ) * (c (2*k+(2*D+1)) (-1) k : ℚ))
  exact_mod_cast pos_of_mul_pos_right hm (by positivity : 0 ≤ (k.factorial : ℚ))

theorem boundary_positive : OMA.R_oeis_a290268_R1.H2 := by
  intro n k hn hk
  let D := (n-1)/2-k
  have hd : 0 < D := by dsimp [D]; omega
  have he : n = 2*k+(2*D+1) := by dsimp [D]; omega
  rw [he]
  exact boundary_coeff_pos k D hd

theorem main_of_negative_powers (h : OMA.R_oeis_a290268_R1.H1) :
    type_of% @OMA.S_oeis_a290268.main :=
  OMA.R_oeis_a290268_R1.main h boundary_positive

end DerivativeBoundary

theorem OMA.solution : OMA.R_oeis_a290268_R1.H2 := DerivativeBoundary.boundary_positive
