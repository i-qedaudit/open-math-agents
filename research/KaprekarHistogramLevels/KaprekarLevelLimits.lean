import KaprekarLevelLeading
import KaprekarMomentLimits

/-! Frequencies under uniform sampling of attainable output histograms. -/
namespace KaprekarLevelLimits
open Filter Polynomial KaprekarImageCodes KaprekarImageWords KaprekarImageCounts KaprekarFiberSpectrum
open KaprekarLevelFormula KaprekarLevelPolynomial KaprekarLevelCoefficients KaprekarLevelLeading
open scoped Topology

theorem level_limit {b v : ℕ} (hb : 4≤b) (pv : 1≤v) :
    Tendsto (fun m : ℕ => (formula b m v:ℚ)/(m:ℚ)^order b v) atTop (𝓝 (lead b v)) := by
  obtain ⟨deg,lc⟩ := leading_term hb pv
  have nz : levelPoly b v≠0 := leadingCoeff_ne_zero.mp (by rw [lc]; unfold lead; split <;> positivity)
  have lim := KaprekarMomentLimits.normalize _ nz
  rw [deg,lc] at lim
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply lim.congr'
  filter_upwards [eventually_ge_atTop v] with n hn
  simp [polynomial_value (by omega : v≤n+1)]

noncomputable def proportion (b : ℕ) (pad : Bool) (w v : ℕ) : ℚ :=
  (level b pad w v).ncard / ((wordImage b pad w).ncard:ℚ)

theorem proportion_eq {b : ℕ} (hb : 2≤b) (pad : Bool) (w v : ℕ) :
    proportion b pad w v=(formula b (w/2) v:ℚ)/(KaprekarMomentFormula.formula b (w/2) 0:ℚ) := by
  have top : ((level b pad w v).ncard:ℚ)=(formula b (w/2) v:ℚ) := by exact_mod_cast exact_level hb pad w v
  have bot : (wordImage b pad w).ncard=KaprekarMomentFormula.formula b (w/2) 0 := by
    rw [Set.ncard_eq_toFinset_card _ (image_finite hb pad w)]
    simpa [KaprekarMomentImages.moment] using KaprekarMomentFormula.exact_moment hb pad w 0
  rw [proportion,top,bot]

theorem singleton_fraction {b e : ℕ} (hb : 4≤b) (pad : Bool) (he : e≤1) :
    Tendsto (fun m : ℕ => proportion b pad (2*m+e) 1) atTop (𝓝 (1/(half b:ℚ))) := by
  have hp : 0<half b := by unfold half; omega
  have lim := (level_limit (v:=1) hb (by decide)).div (KaprekarMomentLimits.histogram_limit
    (show 2≤b by omega)) (by positivity)
  have val : lead b 1/((half b:ℚ)/(rank b).factorial)=1/(half b:ℚ) := by
    simp [lead,order]; field_simp
  rw [← val]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have nz : (m:ℚ)≠0 := by positivity
  rw [proportion_eq (by omega),show (2*m+e)/2=m by omega]
  simp [Pi.div_apply,order,div_div_div_cancel_right₀,nz]

theorem fixed_fraction {b e v : ℕ} (hb : 4≤b) (pad : Bool) (he : e≤1) (hv : 2≤v) :
    Tendsto (fun m : ℕ => (m:ℚ)*proportion b pad (2*m+e) v) atTop
      (𝓝 ((if v=2 then 2 else 1)*(rank b:ℚ)/(half b:ℚ))) := by
  have hp : 0<half b := by unfold half; omega
  have rpos : 1≤rank b := by unfold rank; omega
  have one : v≠1 := by omega
  have lim := (level_limit hb (by omega : 1≤v)).div (KaprekarMomentLimits.histogram_limit
    (show 2≤b by omega)) (by positivity)
  have pred : rank b-1+1=rank b := by omega
  have fac : (rank b).factorial=rank b*(rank b-1).factorial := by
    calc _ = (rank b-1+1).factorial := congrArg Nat.factorial pred.symm
         _ = _ := by rw [Nat.factorial_succ,pred]
  have val : lead b v/((half b:ℚ)/(rank b).factorial)=
      (if v=2 then 2 else 1)*(rank b:ℚ)/(half b:ℚ) := by
    rw [lead,order,if_neg one,fac,Nat.cast_mul]
    field_simp
  rw [← val]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have nz : (m:ℚ)≠0 := by positivity
  rw [proportion_eq (by omega),show (2*m+e)/2=m by omega]
  have powers : (m:ℚ)^rank b=(m:ℚ)^(rank b-1)*m := by rw [← pow_succ,pred]
  simp only [Pi.div_apply,order,if_neg one,powers]
  have h : 0<KaprekarMomentFormula.formula b m 0 := by unfold KaprekarMomentFormula.formula; omega
  have hn : (KaprekarMomentFormula.formula b m 0:ℚ)≠0 := by positivity
  field_simp

end KaprekarLevelLimits
