import NineArithmeticStep
import NineCensusTable
import NineCensusHeight

/-! Local inequalities in a finite certificate for periodic base-nine cores. -/
namespace NineCensusCheck
open NineWidthCore NineCensusTable NineArithmeticStep NineCensusHeight

def localCheck (r : Row) : Bool :=
  match edge r with
  | none => true
  | some y => if height y<height r then true else (height y==height r && listed r)

theorem descends {r y : Row} (valid : localCheck r=true) (step : partialStep r=some y) :
    height y<height r ∨ (height y=height r ∧ listed r=true) := by
  have e : edge r=some y := (edge_eq r).trans step
  simp only [localCheck,e] at valid
  split at valid
  · exact Or.inl (by assumption)
  · exact Or.inr (by simpa using valid)

end NineCensusCheck
