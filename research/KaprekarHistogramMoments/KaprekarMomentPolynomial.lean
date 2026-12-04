import KaprekarMomentCapped
import Mathlib

/-! Polynomial evaluation and the leading coefficient of each weighted occupancy sum. -/
namespace KaprekarMomentPolynomial
open Polynomial Finset
open KaprekarMomentBasis

noncomputable def choosePoly (q d : ℕ) : ℚ[X] :=
  C ((d.factorial : ℚ)⁻¹) * (descPochhammer ℚ d).comp (X+C (q:ℚ))

theorem choose_eval (q d n : ℕ) :
    (choosePoly q d).eval (n : ℚ)=((n+q).choose d : ℚ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [choosePoly,div_eq_inv_mul]

theorem choose_degree (q d : ℕ) : (choosePoly q d).natDegree=d := by
  have nonzero : (d.factorial : ℚ)⁻¹≠0 := by positivity
  rw [choosePoly,natDegree_C_mul_of_isUnit nonzero.isUnit,natDegree_comp,
    descPochhammer_natDegree,natDegree_X_add_C,mul_one]

theorem choose_top (q d : ℕ) : (choosePoly q d).coeff d=(d.factorial : ℚ)⁻¹ := by
  calc _ = (choosePoly q d).leadingCoeff := by
             simpa only [choose_degree] using coeff_natDegree (p:=choosePoly q d)
       _ = _ := by
         have h : (X+C (q:ℚ)).natDegree≠0 := by rw [natDegree_X_add_C]; decide
         rw [choosePoly,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp h,
           (monic_descPochhammer ℚ d).leadingCoeff,leadingCoeff_X_add_C,one_pow,one_mul,mul_one]

noncomputable def poly : List ℕ → ℕ → ℕ → ℚ[X]
  | [], q, i => choosePoly q (q+i)
  | t::ts, q, i => ∑ l ∈ range (t+1), C (KaprekarMomentBasis.coeff t l : ℚ)*poly ts (q+1) (i+l)

theorem poly_eval (ts : List ℕ) (q i n : ℕ) :
    (poly ts q i).eval (n : ℚ)=(binomialSum ts q i n : ℚ) := by
  induction ts generalizing q i with
  | nil => exact choose_eval ..
  | cons t ts ih => simp [poly,binomialSum,Polynomial.eval_finsetSum,ih]

def order (ts : List ℕ) (q i : ℕ) := q+i+ts.length+ts.sum
def numerator (ts : List ℕ) := (ts.map Nat.factorial).prod

theorem degree_bound (ts : List ℕ) (q i : ℕ) :
    (poly ts q i).natDegree≤order ts q i := by
  induction ts generalizing q i with
  | nil => simp [poly,order,choose_degree]
  | cons t ts ih =>
    apply natDegree_sum_le_of_forall_le
    intro l hl
    have h := mem_range.mp hl
    have lim := ih (q+1) (i+l)
    have mul := Polynomial.natDegree_mul_le (p:=C (KaprekarMomentBasis.coeff t l : ℚ)) (q:=poly ts (q+1) (i+l))
    simp only [natDegree_C,zero_add] at mul
    simp only [order,List.length_cons,List.sum_cons] at *
    omega

theorem top_coefficient (ts : List ℕ) (q i : ℕ) :
    (poly ts q i).coeff (order ts q i)=(numerator ts : ℚ)/(order ts q i).factorial := by
  induction ts generalizing q i with
  | nil => simp [poly,order,numerator,choose_top]
  | cons t ts ih =>
    let d:=order (t::ts) q i
    have full : order ts (q+1) (i+t)=d := by simp [d,order]; omega
    change (∑ l∈range (t+1), C _ * poly ts (q+1) (i+l)).coeff d = _
    rw [finsetSum_coeff,Finset.sum_eq_single t]
    · rw [coeff_C_mul,← full,ih,KaprekarMomentBasis.top_coefficient]
      simp [numerator,d,full,div_eq_mul_inv,mul_assoc]
    · intro l hl ne
      have h := mem_range.mp hl
      have lim := degree_bound ts (q+1) (i+l)
      have lt : order ts (q+1) (i+l)<d := by simp [order,d] at *; omega
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (lim.trans_lt lt),mul_zero]
    · simp

end KaprekarMomentPolynomial
