import FiveWords
import FiveArcs
import FivePeriods

/-! Base-five conclusions for the ordinary Kaprekar map on natural numbers. -/
namespace FiveResults
open FiveIndex FiveWords KaprekarDigits

/-- Every positive length occurs on an ordinary base-five cycle. -/
theorem every_period {k : ℕ} (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ Function.minimalPeriod (step 5) m = k := by
  obtain ⟨x, h, period⟩ := FivePeriods.all_periods hk
  exact ⟨numeral x, numeral_pos h, (numeral_period h).trans period⟩

/-- The family of period k = h + 3 has width 2^k + 3. -/
theorem explicit_width (h : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 5 m).length = 2 ^ (h + 3) + 3 ∧
      Function.minimalPeriod (step 5) m = h + 3 := by
  obtain ⟨g, width, period⟩ := FivePeriods.family h
  exact ⟨numeral _, numeral_pos g, (numeral_width g).trans width, (numeral_period g).trans period⟩

/-- Every exponent returning two to either sign of one is divisible by the integer's period. -/
theorem divides_return {x : Index} (h : good x) {k : ℕ}
    (hk : KaprekarTwo.signed (mass x) (2 ^ k) 1) :
    Function.minimalPeriod (step 5) (numeral x) ∣ k := by
  rw [numeral_period h]
  exact FiveArcs.period_dvd h hk

end FiveResults
