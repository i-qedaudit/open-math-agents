import EdgeCorrectors
import EndpointExpansion

/-! Exact rational boundary traces and currents for the first three correction orders. -/
namespace EdgeTraces
open EdgeForms EdgeCorrectors EndpointProfile EndpointExpansion
noncomputable section

def constantTerm (f : Form) : ℚ := -2*(trace f).2
def linearTerm (f : Form) : ℚ := (trace f).1+2*(trace f).2
def pair (f : Form) := (constantTerm f,linearTerm f)

theorem evaluation (f : Form) :
    (constantTerm f:ℝ)+(linearTerm f:ℝ)*limitValue=limitValue*val f 0 := by
  rw [at_boundary,constantTerm,linearTerm]
  push_cast
  linear_combination ((trace f).2:ℝ)*identities.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem order_zero : pair (family 0)=(0,1) ∧ pair (fluxForm 0)=(2,-2) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem order_one : pair (family 1)=(-1/36,-1/36) ∧ pair (fluxForm 1)=(5/18,-23/72) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem order_two : pair (family 2)=(-709/43200,6259/259200) ∧ pair (fluxForm 2)=(173/25920,-257/64800) := by decide +kernel

end
end EdgeTraces
