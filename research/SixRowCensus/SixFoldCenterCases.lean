import SixFoldSteps
import SixFoldArcs

namespace SixFoldCenterCases
open SixFoldColumns SixFoldWords SixFoldState SixFoldLines SixFoldSteps SixFoldArcs

def rightBit (s : ℕ) (o : Bool) (m i : ℕ) := if o then m.testBit i else white s (5-i)
def contact (s : ℕ) (o : Bool) (m : ℕ) := s=0 ∨ ∃ i : Fin 6,white s i=true ∧ rightBit s o m i=true
def tailRule (o c : Bool) (a b : ℕ) := if o then (if c then 3 ≤ a+1+b else long a ∧ long b) else long (a+b)
def centerRule (s : ℕ) (o : Bool) (m : ℕ) := m ∈ options o ∧ contact s o m ∧
  ∀ i : Fin 6,tailRule o (m.testBit i) (age s i) (age s (5-i.val))
instance (a : ℕ) : Decidable (long a) := by unfold long; infer_instance
instance (s : ℕ) (o : Bool) (m : ℕ) : Decidable (contact s o m) := by unfold contact; infer_instance
instance (o c : Bool) (a b : ℕ) : Decidable (tailRule o c a b) := by unfold tailRule; infer_instance
instance (s : ℕ) (o : Bool) (m : ℕ) : Decidable (centerRule s o m) := by unfold centerRule; infer_instance

def middleName (j : Fin 3) := [0,30,63][(j:ℕ)]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem center_cases : ∀ s : Fin 4096, ∀ o : Bool, ∀ j : Fin 3,
    centered s o (middleName j)=true ↔ centerRule s o (middleName j) := by decide +kernel


end SixFoldCenterCases
