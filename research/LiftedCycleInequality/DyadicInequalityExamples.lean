import SeventeenCycleWitness
import ThirtyThreeCycleWitness
import OddFixedInequalityBases

/-! The fixed-point inequality and its periodic counterexamples in bases 17 and 33. -/
namespace DyadicInequalityExamples
open KaprekarDigits OddFixedConsequences TwoPeriodicCycles

theorem fixed_dyadic (v n : ℕ) (reg : regular (2^(v+1)) n) (fix : step (2^(v+1)+1) n=n) :
    FixedCounter.inequality (2^(v+1)+1) n :=
  (CumulativeDigitView.inequality_iff (pow_pos (by decide) _) _).mp (OddFixedInequalityBases.dyadic v reg fix)

theorem base17 :
    (∀ n, regular 16 n → step 17 n=n → FixedCounter.inequality 17 n) ∧
    ∃ n, primitiveCycle 17 25 55 n ∧ ¬FixedCounter.inequality 17 n :=
  ⟨fixed_dyadic 3,SeventeenCycleWitness.witness,SeventeenCycleWitness.cycle.1,SeventeenCycleWitness.violates⟩

theorem base33 :
    (∀ n, regular 32 n → step 33 n=n → FixedCounter.inequality 33 n) ∧
    ∃ n, primitiveCycle 33 16 95 n ∧ ¬FixedCounter.inequality 33 n :=
  ⟨fixed_dyadic 4,ThirtyThreeCycleWitness.witness,ThirtyThreeCycleWitness.cycle.1,ThirtyThreeCycleWitness.violates⟩

end DyadicInequalityExamples
