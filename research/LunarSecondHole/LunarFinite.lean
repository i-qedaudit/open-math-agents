import LunarRenewal
import LunarLocalLimit
/-! Finitely many exceptional cofactor lengths have exponentially small normalized coefficients. -/
namespace LunarFinite
open LunarRenewal LunarLocalLimit Polynomial Finset Filter Set
open scoped Topology
noncomputable section

def Geometric (f : ℕ → ℝ) := ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r < 1 ∧ ∀ k, |f k| ≤ B*r^k

theorem finite_vanish {f : ℕ → ℝ} (g : Geometric f) (a : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*delta a*f (n-a)) atTop (𝓝 0) := by
  obtain ⟨B,r,b,p,u,est⟩ := g
  have limit := (tendsto_self_mul_const_pow_of_lt_one p.le u).mul_const (delta a*B/r^a)
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)*r^n)*(delta a*B/r^a)) atTop (𝓝 0) := by simpa using limit
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop a] with n hn
  have pd := (delta_pos a).le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*delta a)]
  apply (mul_le_mul_of_nonneg_left (est (n-a)) (by positivity : 0 ≤ (n:ℝ)*delta a)).trans_eq
  rw [pow_sub₀ _ p.ne' hn]
  ring

theorem zero_geometric : Geometric (fun _ => 0) := ⟨0,1/2,by norm_num,by norm_num,by norm_num,fun _ => by simp⟩
theorem delta_geometric : Geometric delta := ⟨1,1/2,by norm_num,by norm_num,by norm_num,fun k => by simp [delta]⟩

theorem add {f g : ℕ → ℝ} (a : Geometric f) (b : Geometric g) : Geometric (fun k => f k+g k) := by
  obtain ⟨A,r,pa,pr,rr,fa⟩ := a
  obtain ⟨B,s,pb,ps,ss,gb⟩ := b
  refine ⟨A+B,max r s,by positivity,lt_of_lt_of_le pr (le_max_left _ _),max_lt rr ss,fun k => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((fa k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pr.le (le_max_left _ _) _) pa))
    ((gb k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ps.le (le_max_right _ _) _) pb)))

def normEval (p : Poly) (x : ℝ) := ∑ i∈range (p.natDegree+1),|p.coeff i| *x^i

theorem contractive (t : Poly) (mass : normEval t 1 < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ normEval t r⁻¹ ≤ 1 := by
  have c : Continuous (normEval t) := by unfold normEval; fun_prop
  have e : ∀ᶠ x in 𝓝[>] (1:ℝ),normEval t x < 1 := (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds mass)
  have gt : ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,he⟩ := (gt.and e).exists
  have p : 1 < x := hx
  refine ⟨x⁻¹,by positivity,inv_lt_one_of_one_lt₀ p,?_⟩
  simpa using he.le

theorem absolute_kernel (t : Poly) (z : t.coeff 0=0) {r : ℝ} (p : 0 < r)
    (lt : normEval t r⁻¹ ≤ 1) (k : ℕ) : |(kernel t).coeff k| ≤ r^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [renewal t z]
    cases k with
    | zero => simp [z]
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,zero_add]
      apply (abs_sum_le_sum_abs _ _).trans
      calc _ ≤ ∑ i∈range (k+2), (|t.coeff i| *r⁻¹^i)*r^(k+1) := by
            apply sum_le_sum
            intro i hi
            have le := Nat.le_of_lt_succ (mem_range.mp hi)
            by_cases iz : i=0
            · simp [iz,z]
            · have eq : r^(k+1-i)=r⁻¹^i*r^(k+1) := by
                conv_rhs => rw [← Nat.sub_add_cancel le,pow_add]
                rw [inv_pow]
                field_simp
              rw [abs_mul,mul_assoc,← eq]
              exact mul_le_mul_of_nonneg_left (ih (k+1-i) (by omega)) (abs_nonneg _)
           _ = (∑ i∈range (k+2), |t.coeff i| *r⁻¹^i)*r^(k+1) := by rw [sum_mul]
           _ ≤ r^(k+1) := by
            have subset : (∑ i∈range (k+2), |t.coeff i| *r⁻¹^i) ≤ normEval t r⁻¹ := by
              by_cases case' : k+2 ≤ t.natDegree+1
              · exact sum_le_sum_of_subset_of_nonneg (range_mono case') (fun i _ _ => by positivity)
              · apply le_of_eq (sum_subset (range_mono (by omega : t.natDegree+1 ≤ k+2)) (fun i _ hn => ?_)).symm
                have ge : t.natDegree+1 ≤ i := by simpa using hn
                simp [coeff_eq_zero_of_natDegree_lt (show t.natDegree < i by omega)]
            exact (mul_le_mul_of_nonneg_right (subset.trans lt) (pow_nonneg p.le _)).trans_eq (one_mul _)

theorem fixed_kernel (p t : Poly) (z : t.coeff 0=0) (mass : normEval t 1 < 1) :
    Geometric (fun k => ((p:Series)*kernel t).coeff k) := by
  obtain ⟨r,pr,rr,tilt⟩ := contractive t mass
  refine ⟨normEval p r⁻¹,r,by unfold normEval; positivity,pr,rr,fun k => ?_⟩
  change |((p:Series)*kernel t).coeff k| ≤ _
  rw [coeff_product]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i∈range (k+1),(|p.coeff i| *r⁻¹^i)*r^k := by
          apply sum_le_sum
          intro i hi
          have le := Nat.le_of_lt_succ (mem_range.mp hi)
          have eq : r^(k-i)=r⁻¹^i*r^k := by
            conv_rhs => rw [← Nat.sub_add_cancel le,pow_add]
            rw [inv_pow]
            field_simp
          rw [abs_mul,mul_assoc,← eq]
          exact mul_le_mul_of_nonneg_left (absolute_kernel t z pr tilt (k-i)) (abs_nonneg _)
       _ = (∑ i∈range (k+1),|p.coeff i| *r⁻¹^i)*r^k := by rw [sum_mul]
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg pr.le _)
         by_cases c : k+1 ≤ p.natDegree+1
         · exact sum_le_sum_of_subset_of_nonneg (range_mono c) (fun i _ _ => by positivity)
         · apply le_of_eq (sum_subset (range_mono (by omega : p.natDegree+1 ≤ k+1)) (fun i _ hi => ?_)).symm
           have ge : p.natDegree+1 ≤ i := by simpa using hi
           simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

theorem positive_mass (p : Poly) (pc : ∀ i,0 ≤ p.coeff i) : normEval p 1=p.eval 1 := by
  simp only [normEval,Polynomial.eval_eq_sum_range,abs_of_nonneg (pc _)]

end
end LunarFinite
