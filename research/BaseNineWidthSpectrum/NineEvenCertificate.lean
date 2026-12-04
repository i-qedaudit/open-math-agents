import NineEvenDescent
import NineEvenLow
import NineEvenRangeA
import NineEvenRangeB
import NineEvenRangeC
import NineEvenRangeD
import NineEvenRangeE
import NineEvenRangeF

/-! Assemble the six-step certificate for all even-mass recurrent candidates through core mass 66. -/
namespace NineEvenCertificate
open NineWidthCore NineEvenCandidates NineEvenDescent NinePeriodicCensus RegularCycleCore

theorem verified (r : Row) (positive : NineWidthCore.positive r) (mid : r.mid%2=0)
    (top : r.top%2=0) (bound : mass r≤66) : clears 6 r=true := by
  let N := mass r/2
  obtain ⟨inside,ha,ua,hb,ub⟩ := member positive mid top
  change r∈rows N r.a r.b at inside
  change r.a≤N-4 at ua
  change r.b≤N-r.a-3 at ub
  have lo : 5≤N := by omega
  have hi : N≤33 := by dsimp [N]; omega
  have all : (rows N r.a r.b).all (clears 6)=true := by
    by_cases c1 : N≤23
    · exact NineEvenLow.valid lo c1 ha ua hb ub
    by_cases c2 : N≤26
    · exact NineEvenRangeA.valid (by omega) c2 ha ua hb ub
    by_cases c3 : N≤28
    · exact NineEvenRangeB.valid (by omega) c3 ha ua hb ub
    by_cases c4 : N≤30
    · exact NineEvenRangeC.valid (by omega) c4 ha ua hb ub
    by_cases c5 : N≤31
    · exact NineEvenRangeD.valid (by omega) c5 ha ua hb ub
    by_cases c6 : N≤32
    · exact NineEvenRangeE.valid (by omega) c6 ha ua hb ub
    · exact NineEvenRangeF.valid (by omega) hi ha ua hb ub
  exact List.all_eq_true.mp all _ inside

theorem even_coordinates {n : ℕ} (cycle : RegularCycle 8 n) (ev : mass (row n)%2=0)
    (bound : mass (row n)≤66) : evenRow (row n) := periodic_even verified cycle ev bound

/-- This mass-58 candidate has an odd coordinate for five transitions and is even after the sixth. -/
theorem six_needed :
    let r : Row := ⟨10,1,11,2,12⟩
    positive r ∧ mass r=58 ∧ r.mid%2=0 ∧ r.top%2=0 ∧ clears 5 r=false ∧ clears 6 r=true := by
  decide +kernel

end NineEvenCertificate
