import KaprekarCycleCounts
import SemilinearFiberThresholds

/-! Exact and lower-bound multiplicities of period-k cycles recur by digit length. -/
namespace KaprekarMultiplicityWidths
open KaprekarHistograms KaprekarPeriodWidths KaprekarCycleCounts Function Set

theorem point_multiplicities {b : ℕ} (hb : 2≤b) (k q : ℕ) :
    IsSemilinearSet {w | q≤(points b k w).ncard} ∧
    IsSemilinearSet {w | (points b k w).ncard=q} := by
  let s : Set (Hist b) := {h | minimalPeriod (advance b) h=k+1}
  have hs : IsSemilinearSet s := strata_semilinear hb k
  have bounded (w : ℕ) : {h ∈ s | width b h=w}.Finite :=
    fiber b k w ▸ finite_fiber b k w
  have same (w : ℕ) : (points b k w).ncard = {h ∈ s | width b h=w}.ncard :=
    (KaprekarHistogramPeriods.at_width hb k w).ncard_eq
  simpa only [same] using And.intro (SemilinearFiberThresholds.at_least hs (width b) bounded q)
    (SemilinearFiberThresholds.exactly hs (width b) bounded q)

theorem cycle_multiplicities {b : ℕ} (hb : 2≤b) (k q : ℕ) :
    IsSemilinearSet {w | q≤(cycles b k w).ncard} ∧
    IsSemilinearSet {w | (cycles b k w).ncard=q} := by
  have h := point_multiplicities hb k (q*(k+1))
  simpa only [count_cycles hb,Nat.mul_le_mul_right_iff (Nat.succ_pos k),
    Nat.mul_left_inj (Nat.succ_ne_zero k)] using h

/-- For fixed base, positive least period `k+1` and multiplicity `q`, the widths with
exactly `q` distinct ordinary cycles are ultimately periodic. -/
theorem exactly {b : ℕ} (hb : 2≤b) (k q : ℕ) : ∃ N, ∃ T>0, ∀ w≥N,
    (cycles b k w).ncard=q ↔ (cycles b k (w+T)).ncard=q :=
  Nat.isSemilinearSet_iff_ultimately_periodic.mp (cycle_multiplicities hb k q).2

theorem at_least {b : ℕ} (hb : 2≤b) (k q : ℕ) : ∃ N, ∃ T>0, ∀ w≥N,
    q≤(cycles b k w).ncard ↔ q≤(cycles b k (w+T)).ncard :=
  Nat.isSemilinearSet_iff_ultimately_periodic.mp (cycle_multiplicities hb k q).1

end KaprekarMultiplicityWidths
