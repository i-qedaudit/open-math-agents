import KaprekarMomentLeading
import KaprekarMomentPairs

/-! Normalized moments and the probability of equal digit counts in two independent draws. -/
namespace KaprekarMomentLimits
open Filter Polynomial KaprekarImageCodes KaprekarMomentFormula KaprekarMomentLeading
open KaprekarMomentGeometry KaprekarMomentPairs KaprekarMomentImages
open scoped Topology

private theorem normalize (p : ℚ[X]) (nz : p≠0) :
    Tendsto (fun n : ℕ => p.eval (n:ℚ)/((n:ℚ)+2)^p.natDegree) atTop (𝓝 p.leadingCoeff) := by
  let q : ℚ[X] := (X+C 2)^p.natDegree
  have qq : q≠0 := pow_ne_zero _ (X_add_C_ne_zero 2)
  have same : p.degree=q.degree := by
    rw [degree_eq_natDegree nz,degree_eq_natDegree qq]
    simp [q,natDegree_pow]
  have h := (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq p q same).comp
    (tendsto_natCast_atTop_atTop (R:=ℚ))
  simpa [q,Function.comp_def,leadingCoeff_pow,leadingCoeff_X_add_C] using h

theorem moment_limit {b k : ℕ} (hb : 2≤b) (hk : 1≤k) :
    Tendsto (fun m : ℕ => (formula b m k : ℚ)/(m:ℚ)^(KaprekarMomentGeometry.degree b k))
      atTop (𝓝 (lead b k)) := by
  obtain ⟨deg,lc⟩ := leading_term hb hk
  have nz : momentPoly b k≠0 := leadingCoeff_ne_zero.mp (by rw [lc]; unfold lead; positivity)
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [Function.comp_def,polynomial_value,deg,lc,Nat.cast_add,Nat.cast_ofNat] using normalize _ nz

theorem histogram_limit {b : ℕ} (hb : 2≤b) :
    Tendsto (fun m : ℕ => (formula b m 0 : ℚ)/(m:ℚ)^rank b)
      atTop (𝓝 ((half b:ℚ)/(rank b).factorial)) := by
  obtain ⟨deg,lc⟩ := count_leading hb
  have hp : 0<half b := by unfold half; omega
  have nz : momentPoly b 0≠0 := leadingCoeff_ne_zero.mp (by rw [lc]; positivity)
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [Function.comp_def,polynomial_value,deg,lc,Nat.cast_add,Nat.cast_ofNat] using normalize _ nz

theorem scaled_moments {b k : ℕ} (hb : 2≤b) (hk : 1≤k) :
    Tendsto (fun m : ℕ => (formula b m k : ℚ)/((formula b m 0:ℚ)*(m:ℚ)^(k*KaprekarFiberFactors.interior b)))
      atTop (𝓝 ((rank b).factorial*(k.factorial:ℚ)^KaprekarFiberFactors.interior b/
        ((half b:ℚ)*(KaprekarMomentGeometry.degree b k).factorial))) := by
  have hp : 0<half b := by unfold half; omega
  have lim := (moment_limit hb hk).div (histogram_limit hb) (by positivity)
  convert lim.congr' _ using 1
  · unfold lead
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  filter_upwards [eventually_ge_atTop 1] with m hm
  have ne : (m:ℚ)≠0 := by positivity
  simp only [Pi.div_apply,KaprekarMomentGeometry.degree,pow_add]
  by_cases z : formula b m 0=0
  · simp [z]
  · have nz : (formula b m 0:ℚ)≠0 := by exact_mod_cast z
    field_simp

theorem first_moment {b : ℕ} (hb : 2≤b) (m : ℕ) : formula b m 1=(m+(b-1)).choose (b-1) := by
  have h := KaprekarFiberTotals.sum_fibers hb false (2*m)
  have e := exact_moment hb false (2*m) 1
  simp only [moment,pow_one,show 2*m/2=m by omega] at h e
  exact e.symm.trans h

private theorem relations {b : ℕ} (hb : 2≤b) :
    KaprekarMomentGeometry.degree b 1=b-1 ∧
    2*KaprekarMomentGeometry.degree b 1=rank b+KaprekarMomentGeometry.degree b 2 := by
  unfold KaprekarMomentGeometry.degree KaprekarFiberFactors.interior rank half
  omega

def collisionConstant (b : ℕ) : ℚ :=
  2^KaprekarFiberFactors.interior b * ((b-1).factorial:ℚ)^2 /
     (KaprekarMomentGeometry.degree b 2).factorial

theorem collision_limit {b : ℕ} (hb : 2≤b) :
    Tendsto (fun m : ℕ => (m:ℚ)^rank b*(formula b m 2:ℚ)/(((m+(b-1)).choose (b-1):ℚ)^2))
      atTop (𝓝 (collisionConstant b)) := by
  have l1 := moment_limit (k:=1) hb (by decide)
  have l2 := moment_limit (k:=2) hb (by decide)
  have nonzero : lead b 1 ^ 2 ≠ 0 := by unfold lead; positivity
  have lim := l2.div (l1.pow 2) nonzero
  have eqs := relations hb
  have lc : lead b 2/(lead b 1)^2=collisionConstant b := by
    simp [lead,collisionConstant,eqs.1,div_eq_mul_inv]
    ring
  rw [← lc]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have ne : (m:ℚ)≠0 := by positivity
  have exp : ((m:ℚ)^(KaprekarMomentGeometry.degree b 1))^2 =
      (m:ℚ)^rank b*(m:ℚ)^(KaprekarMomentGeometry.degree b 2) := by
    rw [← pow_mul,← pow_add,Nat.mul_comm,eqs.2]
  change ((formula b m 2:ℚ)/_)/((formula b m 1:ℚ)/_)^2=_
  rw [div_pow,div_div_eq_mul_div,first_moment hb,exp]
  by_cases z : (m+(b-1)).choose (b-1)=0
  · simp [z]
  · have nz : (((m+(b-1)).choose (b-1):ℕ):ℚ)≠0 := by exact_mod_cast z
    field_simp

end KaprekarMomentLimits
