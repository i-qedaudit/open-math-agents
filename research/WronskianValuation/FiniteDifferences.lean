import GridCoefficient

/-! Integer finite differences extract a multivariate coefficient at the highest total degree. -/

namespace Wronskian
open Finset MvPolynomial

def stencil (n : ℕ) (k : Fin (n+1)) : ℤ := (-1)^(n-k.val) * n.choose k.val

theorem stencil_moment (n e : ℕ) (he : e ≤ n) :
    (∑ k : Fin (n+1), stencil n k*(k.val : ℤ)^e) =
      if e = n then (n.factorial : ℤ) else 0 := by
  unfold stencil
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1 : ℤ)^(n-k)*(n.choose k : ℤ)*(k : ℤ)^e)]
  have h := fwdDiff_iter_eq_sum_shift (1 : ℤ) (fun x : ℤ => x^e) n 0
  simp only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_id] at h
  rw [← h]
  split_ifs with hen
  · subst e
    exact congrFun (fwdDiff_iter_eq_factorial (n := n) (R := ℤ)) 0
  · exact congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) (lt_of_le_of_ne he hen)) 0

theorem weighted_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℤ) (n : ℕ) (hdeg : P.totalDegree ≤ Fintype.card ι*n) :
    (∑ t : ι → Fin (n+1), (∏ i, stencil n (t i)) * eval (fun i => ((t i).val : ℤ)) P)
      = (n.factorial : ℤ)^Fintype.card ι * P.coeff (uniform n) := by
  classical
  let e : ι →₀ ℕ := uniform n
  let moments := fun (d : ι →₀ ℕ) => ∏ i, ∑ k : Fin (n+1), stencil n k*(k.val : ℤ)^(d i)
  calc
    _ = ∑ d ∈ P.support, P.coeff d * moments d := by
      simp_rw [eval_eq', mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      unfold moments
      rw [Fintype.prod_sum, mul_sum]
      apply sum_congr rfl
      intro t _
      rw [prod_mul_distrib]
      ring
    _ = P.coeff e * moments e := by
      apply sum_eq_single e
      · intro d hd hne
        obtain ⟨i,hi⟩ := exponent_below _ _ hdeg d hd hne
        have hz := stencil_moment n (d i) hi.le
        rw [if_neg hi.ne] at hz
        unfold moments
        rw [prod_eq_zero (mem_univ i) hz, mul_zero]
      · intro h
        have hz : P.coeff e = 0 := by simpa [mem_support_iff] using h
        rw [hz, zero_mul]
    _ = _ := by
      simp only [moments, e, uniform_apply, stencil_moment n n le_rfl, if_true, prod_const, card_univ]
      exact mul_comm _ _

end Wronskian
