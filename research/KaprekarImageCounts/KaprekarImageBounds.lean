import KaprekarImageFormula
import PaddedKaprekarPeriods

/-! One image bounds all periodic states of the same width, simultaneously over all periods. -/
namespace KaprekarImageBounds
open KaprekarHistograms KaprekarImageWords KaprekarImageCounts KaprekarImageFormula KaprekarWidth
open KaprekarNatural KaprekarDigits Function Set

def ordinaryPeriodic (b w : ℕ) := {n : ℕ | n∈periodicPts (step b) ∧ (b.digits n).length=w}
def paddedPeriodic {b : ℕ} (hb : 2≤b) (w : ℕ) :=
  {v : PaddedKaprekarPeriods.Word b | v∈periodicPts (PaddedKaprekarPeriods.transform hb) ∧ v.1.length=w}

theorem ordinary_bound {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (ordinaryPeriodic b w).ncard ≤ formula b (w/2) := by
  rw [← integer_formula hb]
  refine Set.ncard_le_ncard_of_injOn (encode b) ?_ ?_ ?_
  · intro n hn
    obtain ⟨z,hz,eq⟩ := (bijOn_periodicPts (step b)).surjOn hn.1
    have len := KaprekarCycleCounts.orbit_width hb hz 1
    have wid : (b.digits n).length=w := hn.2
    exact ⟨z,by simpa only [Function.iterate_one,eq,wid] using len.symm,congrArg _ eq⟩
  · intro x hx y hy eq
    apply (bijOn_periodicPts (step b)).injOn hx.1 hy.1
    simpa only [← KaprekarHistogramPeriods.factor_integer hb,Function.comp_apply] using
      congrArg (KaprekarHistogramPeriods.decode b) eq
  · rw [integer_image hb]; exact image_finite hb false w

theorem padded_bound {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (paddedPeriodic hb w).ncard ≤ formula b (w/2) := by
  rw [← exhaustive_formula hb true]
  refine Set.ncard_le_ncard_of_injOn (PaddedKaprekarPeriods.encode (b:=b)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨z,_,eq⟩ := (bijOn_periodicPts (PaddedKaprekarPeriods.transform hb)).surjOn hv.1
    have len : z.1.length=w := by
      calc z.1.length = (PaddedKaprekarPeriods.transform hb z).1.length := (fixed_length ..).symm
           _ = w := eq ▸ hv.2
    exact ⟨z.1,z.2,len,congrArg PaddedKaprekarPeriods.encode eq⟩
  · intro x hx y hy eq
    apply (bijOn_periodicPts (PaddedKaprekarPeriods.transform hb)).injOn hx.1 hy.1
    exact Subtype.ext (same_fixed x.2 y.2 eq)
  · exact image_finite hb true w

end KaprekarImageBounds
