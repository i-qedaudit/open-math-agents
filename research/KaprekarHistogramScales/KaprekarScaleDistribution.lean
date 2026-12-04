import KaprekarScaleConditional
import KaprekarScaleUnion

/-! Uniform sampling of all attainable histograms and its limiting power-cutoff probabilities. -/
namespace KaprekarScaleDistribution
open Finset Filter KaprekarHistograms KaprekarImageCodes KaprekarImageWords KaprekarImageCounts
open KaprekarScaleFamilies KaprekarScaleConditional
open scoped Topology

noncomputable def population {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w : ℕ) :=
  (image_finite hb pad w).toFinset

theorem population_card {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w : ℕ) :
    (population hb pad w).card = (wordImage b pad w).ncard :=
  (Set.ncard_eq_toFinset_card _ (image_finite hb pad w)).symm

noncomputable def share {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w : ℕ) (g : Finset (Hist b)) : ℚ :=
  (g.card:ℚ) / (population hb pad w).card

noncomputable def probability {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w p q : ℕ) : ℚ :=
  share hb pad w (passed b pad w p q (population hb pad w))

private theorem within {b : ℕ} (hb : 2 ≤ b) (pad : Bool) (w d : ℕ) :
    histograms b pad w d ⊆ population hb pad w := by
  intro y hy
  simpa [population] using (contained hb pad w d hy)

private theorem mass {b e j : ℕ} (hb : 2 ≤ b) (pad : Bool) (he : e ≤ 1) (hj : j < half b) :
    Tendsto (fun m : ℕ => share hb pad (2*m+e) (histograms b pad (2*m+e) (half b-j))) atTop
      (𝓝 (1/(half b:ℚ))) := by
  simpa only [share,population_card] using
    (mass_limit (d:=half b-j) hb pad he (by omega) (by omega))

private theorem accepted {b e j : ℕ} (hb : 2 ≤ b) (pad : Bool) (he : e ≤ 1) (hj : j < half b) (p q : ℕ) :
    Tendsto (fun m : ℕ => share hb pad (2*m+e) (passed b pad (2*m+e) p q (histograms b pad (2*m+e) (half b-j))))
      atTop (𝓝 ((if j*q ≤ p then 1 else 0)/(half b:ℚ))) := by
  have eq : KaprekarScaleGeometry.exponent b (half b-j) = j := by unfold KaprekarScaleGeometry.exponent; omega
  have h := (cutoff (d:=half b-j) hb pad he (by omega) (by omega) p q).mul (mass hb pad he hj)
  rw [answer,eq,mul_one_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have card := KaprekarScaleFamilies.card hb pad (show 2 ≤ (2*m+e)/2 by omega)
    (show 1 ≤ half b-j by omega) (show half b-j ≤ half b by omega)
  have nz : (histograms b pad (2*m+e) (half b-j)).card ≠ 0 := by rw [card]; exact (Nat.choose_pos (by omega)).ne'
  simp only [conditional,share]
  exact div_mul_div_cancel₀ (by exact_mod_cast nz)

theorem cutoff_probability {b e : ℕ} (hb : 2 ≤ b) (pad : Bool) (he : e ≤ 1) (p q : ℕ) (hq : 0 < q) :
    Tendsto (fun m : ℕ => probability hb pad (2*m+e) p q) atTop
      (𝓝 ((min (half b) (p/q+1):ℕ)/(half b:ℚ))) := by
  classical
  have hs : 0 < half b := by unfold half; omega
  let families := fun (w j : ℕ) => histograms b pad w (half b-j)
  let good := fun m => ∑ j∈range (half b), share hb pad (2*m+e) (passed b pad (2*m+e) p q (families (2*m+e) j))
  let bulk := fun m => ∑ j∈range (half b), share hb pad (2*m+e) (families (2*m+e) j)
  have gl := tendsto_finsetSum (range (half b)) (fun j hj => accepted hb pad he (mem_range.mp hj) p q)
  rw [← sum_div,KaprekarScaleUnion.exponent_count _ _ _ hq] at gl
  have ml := tendsto_finsetSum (range (half b)) (fun j hj => mass hb pad he (mem_range.mp hj))
  have non : (half b:ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [sum_const,nsmul_eq_mul,card_range,mul_one_div,div_self non] at ml
  change Tendsto good atTop _ at gl
  change Tendsto bulk atTop (𝓝 1) at ml
  have high := gl.add (tendsto_const_nhds (x:=(1:ℚ)) |>.sub ml)
  rw [sub_self,add_zero] at high
  have both (m : ℕ) : good m ≤ probability hb pad (2*m+e) p q ∧ probability hb pad (2*m+e) p q ≤ good m+(1-bulk m) := by
    let w := 2*m+e
    have cp : 0 < (population hb pad w).card := by rw [population_card,count_words hb]; unfold total; omega
    have apart : (range (half b):Set ℕ).PairwiseDisjoint (families w) := by
      intro i hi j hj ne
      have pi := mem_range.mp hi
      have pj := mem_range.mp hj
      exact separate hb pad w (by omega)
    exact KaprekarScaleUnion.fraction_bounds (population hb pad w) (range (half b)) (families w)
      (event b pad w p q) cp (fun j _ => within hb pad w (half b-j)) apart
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le gl high (fun m => (both m).1) (fun m => (both m).2)

end KaprekarScaleDistribution
