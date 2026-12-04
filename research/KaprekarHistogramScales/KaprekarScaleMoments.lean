import KaprekarScaleFamilies

/-! Conditional empirical moments and polynomial tests of the normalized class size. -/
namespace KaprekarScaleMoments
open Finset Filter Polynomial KaprekarImageCodes KaprekarFiberHistogram
open KaprekarScaleFamilies KaprekarScaleGeometry KaprekarScaleLeading
open scoped Topology

def limitMoment (b d k : ℕ) : ℚ :=
  (rank b).factorial * (k.factorial : ℚ) ^ KaprekarScaleGeometry.exponent b d /
    (layerDegree b d k).factorial

noncomputable def average (b : ℕ) (pad : Bool) (w d : ℕ) (g : ℚ → ℚ) : ℚ :=
  let s := histograms b pad w d
  (∑ y∈s, g ((fiber b pad w y).ncard / (((w/2:ℕ):ℚ) ^ KaprekarScaleGeometry.exponent b d))) / s.card

private theorem average_power {b w d : ℕ} (hb : 2 ≤ b) (pad : Bool) (hw : 2 ≤ w/2)
    (pd : 1 ≤ d) (dh : d ≤ half b) (k : ℕ) :
    average b pad w d (·^k) = (KaprekarMomentImages.pairSum b (w/2) k 1 d : ℚ) /
      ((KaprekarMomentImages.pairSum b (w/2) 0 1 d : ℚ) * ((w/2:ℕ):ℚ)^(k*KaprekarScaleGeometry.exponent b d)) := by
  have n := power_eq hb pad hw pd dh 0
  simp only [powerSum,pow_zero,sum_const,smul_eq_mul,mul_one] at n
  unfold average
  simp_rw [div_pow,← Finset.sum_div,← pow_mul,Nat.mul_comm (KaprekarScaleGeometry.exponent b d)]
  have h : (∑ y∈histograms b pad w d, ((fiber b pad w y).ncard:ℚ)^k) = _ :=
    (show _ = (KaprekarMomentImages.pairSum b (w/2) k 1 d:ℚ) by exact_mod_cast power_eq hb pad hw pd dh k)
  rw [h,n]
  ring

theorem moments {b d e : ℕ} (hb : 2 ≤ b) (pad : Bool) (he : e ≤ 1)
    (pd : 1 ≤ d) (dh : d ≤ half b) (k : ℕ) :
    Tendsto (fun m : ℕ => average b pad (2*m+e) d (·^k)) atTop (𝓝 (limitMoment b d k)) := by
  apply (scaled hb pd dh k).congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hw : (2*m+e)/2 = m := by omega
  rw [average_power hb pad (by omega) pd dh,hw]

private theorem average_poly (b : ℕ) (pad : Bool) (w d : ℕ) (P : ℚ[X]) :
    average b pad w d (fun x => P.eval x) =
      ∑ k∈range (P.natDegree+1), P.coeff k * average b pad w d (·^k) := by
  unfold average
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

theorem polynomials {b d e : ℕ} (hb : 2 ≤ b) (pad : Bool) (he : e ≤ 1)
    (pd : 1 ≤ d) (dh : d ≤ half b) (P : ℚ[X]) :
    Tendsto (fun m : ℕ => average b pad (2*m+e) d (fun x => P.eval x)) atTop
      (𝓝 (∑ k∈range (P.natDegree+1), P.coeff k * limitMoment b d k)) := by
  simp_rw [average_poly]
  exact tendsto_finsetSum _ (fun k _ => tendsto_const_nhds.mul (moments hb pad he pd dh k))

end KaprekarScaleMoments
