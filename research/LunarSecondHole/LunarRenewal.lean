import Mathlib

/-! Geometric coefficient bounds for a renewal series with a finite, nonnegative step polynomial. -/
namespace LunarRenewal
open Finset Polynomial
open scoped Polynomial
noncomputable section

abbrev Poly := ℝ[X]
abbrev Series := PowerSeries ℝ

def kernel (t : Poly) : Series := (1-(t:Series))⁻¹

theorem identity (t : Poly) (z : t.coeff 0=0) : (1-(t:Series))*kernel t=1 := by
  have h : PowerSeries.constantCoeff (1-(t:Series))≠0 := by
    rw [map_sub,map_one,← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,z]
    norm_num
  exact PowerSeries.mul_inv_cancel _ h

theorem coeff_product (p : Poly) (f : Series) (n : ℕ) :
    ((p:Series)*f).coeff n=∑ k∈range (n+1),p.coeff k*f.coeff (n-k) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]

theorem renewal (t : Poly) (z : t.coeff 0=0) (k : ℕ) :
    (kernel t).coeff k=(if k=0 then 1 else 0)+
        ∑ i∈range (k+1),t.coeff i*(kernel t).coeff (k-i) := by
  have h := congrArg (fun s : Series => s.coeff k) (identity t z)
  simp only [sub_mul,one_mul,map_sub,coeff_product,PowerSeries.coeff_one] at h
  simpa only [eq_comm (a:=0)] using (sub_eq_iff_eq_add.mp h)

theorem partial_eval (p : Poly) (pc : ∀ i, 0 ≤ p.coeff i) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (∑ i∈range k,p.coeff i*x^i) ≤ p.eval x := by
  let n := max k (p.natDegree+1)
  rw [Polynomial.eval_eq_sum_range' (n:=n) (by dsimp [n]; omega)]
  apply sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
  exact fun i _ _ => mul_nonneg (pc i) (pow_nonneg hx i)

theorem geometric (t : Poly) (z : t.coeff 0=0) (pc : ∀ i,0 ≤ t.coeff i)
    {r : ℝ} (hr : 0 < r) (tilt : t.eval r⁻¹ ≤ 1) (k : ℕ) :
    0 ≤ (kernel t).coeff k ∧ (kernel t).coeff k ≤ r^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [renewal t z]
    cases k with
    | zero => simp [z]
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,zero_add]
      constructor
      · apply sum_nonneg
        intro i hi
        by_cases iz : i=0
        · simp [iz,z]
        · exact mul_nonneg (pc i) (ih (k+1-i) (by omega)).1
      · calc
          _ ≤ ∑ i∈range (k+1+1), (t.coeff i*r⁻¹^i)*r^(k+1) := by
            apply sum_le_sum
            intro i hi
            have le := Nat.le_of_lt_succ (mem_range.mp hi)
            by_cases iz : i=0
            · simp [iz,z]
            · have b := (ih (k+1-i) (by omega)).2
              have eq : r^(k+1-i)=r⁻¹^i*r^(k+1) := by
                conv_rhs => rw [← Nat.sub_add_cancel le,pow_add]
                rw [inv_pow]
                field_simp
              rw [mul_assoc,← eq]
              exact mul_le_mul_of_nonneg_left b (pc i)
          _ = (∑ i∈range (k+1+1),t.coeff i*r⁻¹^i)*r^(k+1) := by rw [sum_mul]
          _ ≤ r^(k+1) := by
            exact (mul_le_mul_of_nonneg_right ((partial_eval t pc (inv_nonneg.mpr hr.le) _).trans tilt) (pow_nonneg hr.le _)).trans_eq (one_mul _)

theorem polynomial_bound (p t : Poly) (z : t.coeff 0=0) (pc : ∀ i,0 ≤ t.coeff i)
    {r : ℝ} (hr : 0 < r) (tilt : t.eval r⁻¹ ≤ 1) (hinv : r⁻¹ ≤ 2)
    (a : ℕ) (deg : p.natDegree < a) (k : ℕ) :
    |((p:Series)*kernel t).coeff k| ≤ (∑ i∈range a,|p.coeff i| *2^i)*r^k := by
  rw [coeff_product]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ i∈range (k+1), (|p.coeff i| *2^i)*r^k := by
          apply sum_le_sum
          intro i hi
          have le := Nat.le_of_lt_succ (mem_range.mp hi)
          obtain ⟨lo,bound⟩ := geometric t z pc hr tilt (k-i)
          rw [abs_mul,abs_of_nonneg lo]
          have eq : r^(k-i)=r⁻¹^i*r^k := by
            conv_rhs => rw [← Nat.sub_add_cancel le,pow_add]
            rw [inv_pow]
            field_simp
          apply (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans
          rw [eq,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hinv i) (abs_nonneg _)) (pow_nonneg hr.le _)
       _ = (∑ i∈range (k+1), |p.coeff i| *2^i)*r^k := by rw [sum_mul]
       _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
          by_cases ck : k+1 ≤ a
          · exact sum_le_sum_of_subset_of_nonneg (range_mono ck) (fun i _ _ => by positivity)
          · apply le_of_eq (sum_subset (range_mono (by omega : a ≤ k+1)) (fun i _ hi => ?_)).symm
            have ge : a ≤ i := by simpa using hi
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_le ge)]

end
end LunarRenewal
