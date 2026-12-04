import KaprekarScaleDistribution
import KaprekarFiberIntegers

/-! The cutoff law as the width runs through all integers, also for ordinary numeral inputs. -/
namespace KaprekarScaleWidths
open Finset Filter KaprekarHistograms KaprekarImageCodes KaprekarImageWords KaprekarImageCounts
open KaprekarScaleConditional KaprekarScaleDistribution KaprekarFiberIntegers KaprekarFiberHistogram
open scoped Topology

theorem combine {α : Type*} [TopologicalSpace α] {f : ℕ → α} {z : α}
    (limits : ∀ e ≤ 1, Tendsto (fun m : ℕ => f (2*m+e)) atTop (𝓝 z)) : Tendsto f atTop (𝓝 z) := by
  apply Filter.tendsto_def.mpr
  intro u hu
  obtain ⟨i,hi⟩ := eventually_atTop.mp ((limits 0 (by omega)).eventually hu)
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((limits 1 (by omega)).eventually hu)
  apply eventually_atTop.mpr
  refine ⟨2*(max i j),fun n hn => ?_⟩
  have a := hi (n/2) (by omega)
  have b := hj (n/2) (by omega)
  by_cases h : n%2 = 0
  · rwa [show 2*(n/2)+0 = n by omega] at a
  · rwa [show 2*(n/2)+1 = n by omega] at b

theorem cutoff_widths {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (p q : ℕ) (hq : 0 < q) :
    Tendsto (fun w => probability hb pad w p q) atTop (𝓝 ((min (half b) (p/q+1):ℕ)/(half b:ℚ))) :=
  combine fun _ he => cutoff_probability hb pad he p q hq

noncomputable def integerProbability (b w p q : ℕ) : ℚ :=
  ({h∈integerImage b w | (integerFiber b w h).ncard ^ q ≤ (w/2) ^ p}.ncard:ℚ) / (integerImage b w).ncard

theorem integer_eq {b : ℕ} (hb : 2 ≤ b) (w p q : ℕ) :
    integerProbability b w p q = probability hb false w p q := by
  classical
  have eq : (↑(passed b false w p q (population hb false w)):Set (Hist b)) =
      {h∈integerImage b w | (integerFiber b w h).ncard ^ q ≤ (w/2) ^ p} := by
    ext h
    simp [passed,population,event,integer_image hb,(positional_bijection hb w h).ncard_eq]
  rw [integerProbability,← eq,Set.ncard_coe_finset,integer_image hb,probability,share,population_card]

theorem integer_cutoff {b : ℕ} (hb : 2 ≤ b) (p q : ℕ) (hq : 0 < q) :
    Tendsto (fun w => integerProbability b w p q) atTop (𝓝 ((min (half b) (p/q+1):ℕ)/(half b:ℚ))) := by
  simpa only [integer_eq hb] using cutoff_widths hb false p q hq

end KaprekarScaleWidths
