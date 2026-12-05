import DyadicSource

namespace DiceValuation

open Polynomial FFL_A402341

/-- The face weights of one die start at zero. -/
noncomputable def geom (b : ℕ) : ℕ[X] := ∑ i ∈ Finset.range b, X^i

noncomputable def castPoly (p : ℕ[X]) : ℤ[X] := p.map (Nat.castRingHom ℤ)

@[simp] theorem castPoly_mul (p q : ℕ[X]) : castPoly (p*q) = castPoly p * castPoly q := by
  simp [castPoly]
@[simp] theorem castPoly_pow (p : ℕ[X]) (k : ℕ) : castPoly (p^k) = castPoly p ^ k := by
  simp [castPoly]
@[simp] theorem castPoly_coeff (p : ℕ[X]) (i : ℕ) : (castPoly p).coeff i = (p.coeff i : ℤ) := by
  simp [castPoly]

theorem geom_double (b : ℕ) : geom (2*b) = geom b * (1+X^b) := by
  rw [two_mul, geom, Finset.sum_range_add]
  simp only [pow_add, geom, mul_add, mul_one, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem geom_coeff (b i : ℕ) : (geom b).coeff i = if i < b then 1 else 0 := by
  classical
  simp [geom, coeff_X_pow]

theorem center_of_pair {b : ℕ} (hb : 0 < b) : ((geom b)^2).coeff (b-1) = b := by
  rw [pow_two, geom, Finset.mul_sum, finsetSum_coeff]
  change (∑ i ∈ Finset.range b, (geom b * X^i).coeff (b-1)) = b
  calc
    _ = ∑ i ∈ Finset.range b, 1 := by
          apply Finset.sum_congr rfl
          intro i hi
          have h := Finset.mem_range.mp hi
          have he : b-1 = (b-1-i)+i := by omega
          rw [he, coeff_mul_X_pow, geom_coeff, if_pos (by omega)]
    _ = _ := by simp

theorem digit_single (i : ℕ) : s (2^i) = 1 := by
  induction i with
  | zero => simpa using s_one
  | succ i ih => simpa only [pow_succ', s_two_mul] using ih

theorem good_bit (i : ℕ) : Good (2^i) ((1+X^(2^i))^2) := by
  induction i with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ i ih => simpa only [pow_succ'] using good_double (digit_single i) ih

theorem good_geom (i : ℕ) : Good (2^i-1) (castPoly ((geom (2^i))^2)) := by
  induction i with
  | zero => exact ⟨0, zero_mem _, by simp [geom,castPoly]⟩
  | succ i ih =>
    rw [pow_succ', geom_double, mul_pow, castPoly_mul]
    have hi : 0 < 2^i := by positivity
    have ha : 2*2^i-1 = (2^i-1)+2^i := by omega
    rw [ha]
    apply good_mul ih
    simpa [castPoly] using good_bit i

/-- One factor for each face-count exponent. Repeated entries represent repeated dice. -/
noncomputable def dice (exponents : List ℕ) : ℕ[X] :=
  (exponents.map fun e => geom (2^e)).prod

def spanWidth (exponents : List ℕ) : ℕ := (exponents.map fun e => 2^e-1).sum

theorem good_dice (exponents : List ℕ) : Good (spanWidth exponents) (castPoly ((dice exponents)^2)) := by
  induction exponents with
  | nil => exact ⟨0, zero_mem _, by simp [spanWidth,dice,castPoly]⟩
  | cons i is ih =>
    simp only [spanWidth, dice, List.map_cons, List.prod_cons, List.sum_cons, mul_pow, castPoly_mul] at *
    exact good_mul (good_geom i) ih

end DiceValuation
