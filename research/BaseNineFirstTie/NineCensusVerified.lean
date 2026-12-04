import NineCensusLower
import NineCensusMiddle
import NineCensusUpper
import NinePeriodicCensus

/-! Assemble the finite certificates and apply them to every ordinary regular cycle in range. -/
namespace NineCensusVerified
open NineWidthCore NineCensusTable NineCensusCheck NinePeriodicCensus RegularCycleCore

theorem verified (r : Row) (pos : positive r) (small : mass r≤33) : localCheck r=true := by
  obtain ⟨a,ha,member⟩ := List.mem_flatMap.mp (enumerated r pos)
  have lower : 8 ≤ mass r := by
    rcases pos with ⟨h1,h2,h3,h4,h5⟩
    dsimp [mass]
    omega
  have good : (rowsPart (mass r) a).all localCheck=true := by
    by_cases low : mass r≤25
    · exact NineCensusLower.bands lower low ha
    by_cases mid : mass r≤30
    · exact NineCensusMiddle.bands (by omega) mid ha
    · exact NineCensusUpper.bands (by omega) small ha
  exact List.all_eq_true.mp good _ member

theorem catalogue_at_mass {n : ℕ} (cycle : RegularCycle 8 n) (small : mass (row n)≤33) :
    listed (row n)=true := complete verified cycle small

theorem catalogue {n : ℕ} (cycle : RegularCycle 8 n) (small : (Nat.digits 9 n).length≤35) :
    listed (row n)=true := catalogue_at_mass cycle (mass_bound cycle small)

end NineCensusVerified
