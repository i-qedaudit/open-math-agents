import EdgeDivision
import EdgeScalarData

/-! The concrete data for division in the physical endpoint coordinate. -/
namespace EdgeSeries
open EdgeDivision EdgeScalarData EdgeTraces EdgeHyperbolic
noncomputable section

def data : Data where
  g0 := numerator constantTerm
  g1 := numerator linearTerm
  h0 := denominator constantTerm
  h1 := denominator linearTerm
  unit := shiftUnit
  g00 := first_rows.1
  g10 := first_rows.2.1
  h00 := first_rows.2.2.1
  h10 := first_rows.2.2.2.1
  h11 := by have h := first_rows; tauto
  start := by simpa only [shiftUnit,PowerSeries.coeff_mk] using coordinate_coefficients.2.1

theorem physical_coordinate : coord data=coordinate := factor_coordinate.symm

end
end EdgeSeries
