import research.PrimitiveThreeSquares.TwiceInitial
import research.PrimitiveThreeSquares.TwiceOrders

/-!
# The two-representation conjecture

For OEIS A223733 the two bounded parts hold unconditionally in Lean.
The statement for all natural numbers follows from the classical inputs
below. On November 29 @hafidh561 identified the small-class classification
route on the A223733 desk; the sibling A223732 work credited @loisperrigon.
The inputs comprise two representation formulas, genus divisibility,
and the Watkins–Klaise classification of quadratic orders of small class
number. The sharper congruence restriction on discriminants is established
by 45186 explicit reduced forms in the imported certificate.
-/

namespace ThreeSquareTwiceHeinz
open ThreeSquareOrders ThreeSquareTwice ThreeSquareTwiceInitial OMA.S_oeis_a223733

theorem greatest (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : SmallOrderTable) :
    IsGreatest {n : ℕ | IsTerm n} 1885 :=
  ⟨endpoint_term,fun _ term ↦ upper_bound gauss euler genera table term⟩

theorem heinz (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : SmallOrderTable) :
    type_of% @OMA.S_oeis_a223733.main :=
  ⟨endpoint_term,exactly_147,(greatest gauss euler genera table).2⟩

theorem full_sequence_cardinality (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : SmallOrderTable) :
    {n : ℕ | IsTerm n}.ncard=147 := by
  have eq : {n : ℕ | IsTerm n}={n : ℕ | n≤1885 ∧ IsTerm n} := by
    ext n
    exact ⟨fun h ↦ ⟨upper_bound gauss euler genera table h,h⟩,And.right⟩
  rw [eq,exactly_147]

end ThreeSquareTwiceHeinz
