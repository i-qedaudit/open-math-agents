import DiceOptimal

open Polynomial

/-- Statement at the literal finite geometric sum for every positive face count. -/
example (b : ℕ) (hb : 0 < b) :
    (∀ t : ℕ, padicValNat 2 (((∑ j ∈ Finset.range b, (X : ℕ[X])^j)^(2*t)).coeff (t*(b-1))) =
      (Nat.digits 2 (t*(b-1))).sum) ↔ ∃ e : ℕ, b = 2^e :=
  DiceValuation.classify_faces b hb

example (es : List ℕ) (t : ℕ) :
    let D := t * (es.map fun e => 2^e-1).sum
    let P := (es.map fun e => ∑ j ∈ Finset.range (2^e), (X : ℕ[X])^j).prod
    0 < (P^(2*t)).coeff D ∧ padicValNat 2 ((P^(2*t)).coeff D) = (Nat.digits 2 D).sum :=
  DiceValuation.mixed_valuation es t

example (es : List ℕ) (r t : ℕ) (hr : 0 < r) :
    let D := 2^(r-1) * (t * (es.map fun e => 2^e-1).sum)
    let P := (es.map fun e => ∑ j ∈ Finset.range (2^e), (X : ℕ[X])^j).prod
    (2:ℤ)^((Nat.digits 2 D).sum+r) ∣ ((P^(2^r*t)).coeff D : ℤ) - ((2*D).choose D : ℤ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  exact DiceValuation.mixed_congruence es k t

example (r : ℕ) (hr : 2 ≤ r) :
    let b := 2^r
    let D := 2^(r-1)*(b-1)
    ¬(2:ℤ)^((Nat.digits 2 D).sum+r+1) ∣
      (((∑ j ∈ Finset.range b, (X : ℕ[X])^j)^b).coeff D : ℤ) - ((2*D).choose D : ℤ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact DiceValuation.sharp_equal_faces k (by omega)

example :
    let P := (∑ j ∈ Finset.range 4, (X : ℕ[X])^j) * (∑ j ∈ Finset.range 8, (X : ℕ[X])^j)
    (P^2).coeff 10 = 108 ∧ ¬(2:ℤ)^4 ∣ ((P^2).coeff 10 : ℤ) - ((20:ℕ).choose 10 : ℤ) :=
  DiceValuation.sharp_first_bit
