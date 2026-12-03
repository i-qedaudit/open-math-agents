import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Fin

/-! A closer 5 by 5 invisible square in the positive integer lattice.
Compare Goodrich, Mbirika and Nielsen, arXiv:1805.03186, Remark 5.3.
The companion Python search assigns primes 2 and 3 to their residue
classes and uses thirteen more primes to cover the remaining cells. -/
namespace InvisibleSquareFive

/-- Every lattice point of the square is invisible from the origin. -/
def Hidden (x y : ℕ) : Prop :=
  ∀ i j : Fin 5, 1 < Nat.gcd (x+i.val) (y+j.val)

instance (x y : ℕ) : Decidable (Hidden x y) :=
  inferInstanceAs (Decidable (∀ _ _ : Fin 5, _))

def squaredDistance (x y : ℕ) := x*x+y*y

theorem new_square : Hidden 32757207314 422743837502 := by decide

theorem squared_distance : squaredDistance 32757207314 422743837502 =
    179785386776929756694600 := by decide

/-- The ratio of distances from the origin in Remark 5.3 and here exceeds 6006. -/
theorem comparison_with_remark :
    6006^2 * squaredDistance 32757207314 422743837502 <
      squaredDistance 129963314 2546641254872348 := by decide

end InvisibleSquareFive
