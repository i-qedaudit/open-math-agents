import GridCoefficient

namespace Wronskian
open Finset MvPolynomial

noncomputable section
variable {ι R : Type*} [CommRing R]

def scaleVariables (a : ι → R) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval (fun i => C (a i)*X i)

theorem scale_monomial (a : ι → R) (d : ι →₀ ℕ) (c : R) :
    scaleVariables a (monomial d c) = monomial d (c*d.prod (fun i j => a i^j)) := by
  rw [scaleVariables, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, MvPolynomial.algebraMap_eq,
    map_mul, map_prod, map_pow, mul_assoc]

theorem coeff_scale_variables (a : ι → R) (P : MvPolynomial ι R) (d : ι →₀ ℕ) :
    coeff d (scaleVariables a P) = coeff d P * d.prod (fun i j => a i^j) := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum, coeff_sum]
  simp only [scale_monomial, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem coeff_uniform_scale [Fintype ι] (n : ℕ) (a : ι → R) (P : MvPolynomial ι R) :
    coeff (uniform n) (scaleVariables a P) = coeff (uniform n) P * (∏ i, a i)^n := by
  rw [coeff_scale_variables, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [uniform_apply, Finset.prod_pow]

theorem coeff_uniform_rename [Fintype ι] (n : ℕ) (e : Equiv.Perm ι) (P : MvPolynomial ι R) :
    coeff (uniform n) (rename e P) = coeff (uniform n) P := by
  have he : (uniform n).mapDomain e = uniform n := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  conv_lhs => rw [← he]
  exact coeff_rename_mapDomain e e.injective P (uniform n)

end
end Wronskian
