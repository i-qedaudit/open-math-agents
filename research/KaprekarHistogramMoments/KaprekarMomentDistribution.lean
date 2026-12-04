import KaprekarMomentSampling

/-! All polynomial test functions of the rescaled sizes under uniform sampling of histograms. -/
namespace KaprekarMomentDistribution
open Finset Polynomial Filter KaprekarMomentFormula KaprekarMomentLimits KaprekarMomentImages
open KaprekarImageCodes KaprekarImageCounts KaprekarFiberHistogram
open scoped Topology

noncomputable def average {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (g : ℚ → ℚ) : ℚ :=
  let s := (image_finite hb pad w).toFinset
  (∑ h∈s, g ((fiber b pad w h).ncard/(((w/2:ℕ):ℚ)^KaprekarFiberFactors.interior b))) / s.card

def limitMoment (b k : ℕ) : ℚ :=
  if k=0 then 1 else (rank b).factorial*(k.factorial:ℚ)^KaprekarFiberFactors.interior b/
    ((half b:ℚ)*(KaprekarMomentGeometry.degree b k).factorial)

private theorem class_count {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    (image_finite hb pad w).toFinset.card=formula b (w/2) 0 := by
  simpa [moment] using exact_moment hb pad w 0

private theorem average_power {b : ℕ} (hb : 2≤b) (pad : Bool) (w k : ℕ) :
    average hb pad w (·^k) = (formula b (w/2) k:ℚ)/
      ((formula b (w/2) 0:ℚ)*((w/2:ℕ):ℚ)^(k*KaprekarFiberFactors.interior b)) := by
  rw [average,class_count hb pad w]
  simp_rw [div_pow,← Finset.sum_div,← pow_mul,Nat.mul_comm (KaprekarFiberFactors.interior b)]
  have converted : (∑ h∈(image_finite hb pad w).toFinset, ((fiber b pad w h).ncard:ℚ)^k) =
      (formula b (w/2) k:ℚ) := by exact_mod_cast exact_moment hb pad w k
  rw [converted]
  ring

theorem empirical_moment {b : ℕ} (hb : 2≤b) (pad : Bool) {e : ℕ} (he : e≤1) (k : ℕ) :
    Tendsto (fun m : ℕ => average hb pad (2*m+e) (·^k)) atTop (𝓝 (limitMoment b k)) := by
  have hw (m : ℕ) : (2*m+e)/2=m := by omega
  simp_rw [average_power,hw]
  by_cases zero : k=0
  · subst k
    have positive (m : ℕ) : 0<formula b m 0 := by unfold formula; omega
    have equal (m : ℕ) : (formula b m 0:ℚ)/((formula b m 0:ℚ)*(m:ℚ)^(0*KaprekarFiberFactors.interior b))=1 := by
      have h := positive m
      simp [show (formula b m 0:ℚ)≠0 by positivity]
    simpa only [equal,limitMoment,if_true] using (tendsto_const_nhds (x:=(1:ℚ)) (f:=atTop (α:=ℕ)))
  · simpa only [limitMoment,if_neg zero] using scaled_moments hb (k:=k) (by omega)

private theorem average_poly {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (p : ℚ[X]) :
    average hb pad w (fun y => p.eval y)=
      ∑ k∈range (p.natDegree+1), p.coeff k*average hb pad w (·^k) := by
  unfold average
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

theorem polynomial_tests {b : ℕ} (hb : 2≤b) (pad : Bool) {e : ℕ} (he : e≤1) (p : ℚ[X]) :
    Tendsto (fun m : ℕ => average hb pad (2*m+e) (fun y => p.eval y)) atTop
      (𝓝 (∑ k∈range (p.natDegree+1), p.coeff k*limitMoment b k)) := by
  simp_rw [average_poly]
  exact tendsto_finsetSum _ (fun k _ => tendsto_const_nhds.mul (empirical_moment hb pad he k))

theorem uniform_bound {b : ℕ} (hb : 2≤b) (pad : Bool) {w : ℕ} (hw : 2≤w/2)
    {y : KaprekarHistograms.Hist b} (hy : y∈KaprekarImageWords.wordImage b pad w) :
    (fiber b pad w y).ncard≤3*(w/2)^KaprekarFiberFactors.interior b := by
  obtain ⟨c,ok,rfl⟩ := (KaprekarImageCodes.canonical hb pad w _).mp hy
  rw [KaprekarFiberSizes.count_fiber hb pad ok]
  have pos : 0<(w/2)^KaprekarFiberFactors.interior b := pow_pos (by omega) _
  cases c with
  | flat => change 1≤_; omega
  | one j =>
    have small : (KaprekarFiberSizes.singles b j).card≤2 :=
      (Finset.card_filter_le ..).trans Finset.card_le_two
    change (KaprekarFiberSizes.singles b j).card≤_
    omega
  | many a d p =>
    obtain ⟨pa,ah,pd,dh,rng,cap⟩ := ok
    rw [KaprekarFiberEndpoints.many_weight pa ah pd dh rng]
    let s:=Icc (max (a-1) d) (KaprekarFiberFactors.interior b)
    have count : s.card≤KaprekarFiberFactors.interior b := by
      dsimp only [s]; rw [Nat.card_Icc]; omega
    have bp : (∏ j∈s, (p.count j+1))≤(w/2)^KaprekarFiberFactors.interior b := calc
      _ ≤ ∏ _j∈s, w/2 := Finset.prod_le_prod' (fun j _ => by have := Multiset.count_le_card j p; omega)
      _ = _ := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right' (by omega) count
    have lo : KaprekarFiberEndpoints.lowExtra b a d p≤1 := by unfold KaprekarFiberEndpoints.lowExtra; split <;> decide
    have hi : KaprekarFiberEndpoints.highExtra b a d p≤1 := by unfold KaprekarFiberEndpoints.highExtra; split <;> decide
    change (∏ j∈s, (p.count j+1))+_+_≤_
    omega

end KaprekarMomentDistribution
