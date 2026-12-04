import KaprekarScaleGeometry
import KaprekarLevelCoefficients
import KaprekarMomentLimits

/-! Leading coefficients and conditional moments on each dominant endpoint family. -/
namespace KaprekarScaleLeading
open Polynomial Finset Filter KaprekarImageCodes KaprekarMomentTerms KaprekarMomentWindows
open KaprekarMomentFormula KaprekarMomentImages KaprekarMomentPolynomial KaprekarMomentGeometry
open KaprekarScaleGeometry KaprekarLevelCoefficients
open scoped Topology

def layerLead (b d k : ℕ) : ℚ := (k.factorial:ℚ)^(KaprekarScaleGeometry.exponent b d)/(layerDegree b d k).factorial

private theorem sum_small {α : Type*} (xs : List α) (D : ℕ) (f : α → ℚ[X])
    (h : ∀ c∈xs, Shape D 0 (f c)) : Shape D 0 (xs.map f).sum := by
  induction xs with
  | nil => exact zero_shape _
  | cons c xs ih =>
    simpa only [List.map_cons,List.sum_cons,add_zero] using
      shape_add (h c List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem c hx))

theorem leading {b d : ℕ} (hb : 2≤b) (pd : 1≤d) (dh : d≤half b) (k : ℕ) :
    (familyPoly b 1 d k).natDegree=layerDegree b d k ∧ (familyPoly b 1 d k).leadingCoeff=layerLead b d k := by
  let D:=layerDegree b d k
  have lower : Shape D 0 ((mixed k).map (termPoly b 1 d)).sum := by
    apply sum_small; intro c hc
    by_cases ok : enabled b 1 d c
    · rw [termPoly,if_pos ok]
      exact negligible ((degree_bound ..).trans_lt (mixed_lower hb pd dh hc ok))
    · rw [termPoly,if_neg ok]; exact zero_shape _
  have en : enabled b 1 d (plain k) := by simp [enabled,plain]
  have top : Shape D (layerLead b d k) (termPoly b 1 d (plain k)) := by
    rw [termPoly,if_pos en]
    obtain ⟨deg,val⟩ := pure hb dh k
    refine ⟨(degree_bound ..).trans deg.le,?_⟩
    change (poly _ 0 0).coeff (layerDegree b d k)=layerLead b d k
    rw [← deg,top_coefficient,val,deg,layerLead,Nat.cast_pow]
  have both : Shape D (layerLead b d k) (familyPoly b 1 d k) := by
    simpa only [familyPoly,terms,List.map_cons,List.sum_cons,add_zero] using shape_add top lower
  have nz : layerLead b d k≠0 := by unfold layerLead; positivity
  have deg := natDegree_eq_of_le_of_coeff_ne_zero both.1 (both.2 ▸ nz)
  exact ⟨deg,by rw [← coeff_natDegree,deg]; exact both.2⟩

theorem power_limit {b d : ℕ} (hb : 2≤b) (pd : 1≤d) (dh : d≤half b) (k : ℕ) :
    Tendsto (fun m : ℕ => (pairSum b m k 1 d:ℚ)/(m:ℚ)^layerDegree b d k)
      atTop (𝓝 (layerLead b d k)) := by
  obtain ⟨deg,lc⟩ := leading hb pd dh k
  have nz : familyPoly b 1 d k≠0 := leadingCoeff_ne_zero.mp (by rw [lc]; unfold layerLead; positivity)
  have l := KaprekarMomentLimits.normalize _ nz
  rw [deg,lc] at l
  have val (n : ℕ) : (familyPoly b 1 d k).eval (n:ℚ)=(pairSum b (n+2) k 1 d:ℚ) := by
    rw [family_value,pair_formula le_rfl (pd.trans dh) pd dh,Nat.add_sub_cancel]
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [val,Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using l

theorem scaled {b d : ℕ} (hb : 2≤b) (pd : 1≤d) (dh : d≤half b) (k : ℕ) :
    Tendsto (fun m : ℕ => (pairSum b m k 1 d:ℚ)/
      ((pairSum b m 0 1 d:ℚ)*(m:ℚ)^(k*KaprekarScaleGeometry.exponent b d))) atTop
      (𝓝 ((rank b).factorial*(k.factorial:ℚ)^KaprekarScaleGeometry.exponent b d/(layerDegree b d k).factorial)) := by
  have non : layerLead b d 0≠0 := by unfold layerLead; positivity
  have lim := (power_limit hb pd dh k).div (power_limit hb pd dh 0) non
  have eq : layerLead b d k/layerLead b d 0=
      (rank b).factorial*(k.factorial:ℚ)^KaprekarScaleGeometry.exponent b d/(layerDegree b d k).factorial := by
    simp [layerLead,layerDegree,div_eq_mul_inv]; ring
  rw [← eq]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have nz : (m:ℚ)≠0 := by positivity
  simp only [Pi.div_apply,layerDegree,zero_mul,add_zero,pow_add]
  by_cases z : pairSum b m 0 1 d=0
  · simp [z]
  · have ne : (pairSum b m 0 1 d:ℚ)≠0 := by exact_mod_cast z
    field_simp

end KaprekarScaleLeading
