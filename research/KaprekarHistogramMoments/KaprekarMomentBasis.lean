import Mathlib

/-! Binomial-basis coefficients of the positive occupancy moments. -/
namespace KaprekarMomentBasis

def coeff (k l : ℕ) := l.factorial*Nat.stirlingSecond (k+1) (l+1)

theorem top_coefficient (k : ℕ) : coeff k k=k.factorial := by simp [coeff, Nat.stirlingSecond_self]
theorem outside {k l : ℕ} (h : k<l) : coeff k l=0 := by
  simp [coeff,Nat.stirlingSecond_eq_zero_of_lt (show k+1<l+1 by omega)]

private theorem next (k l : ℕ) : coeff (k+1) (l+1)=(l+2)*coeff k (l+1)+(l+1)*coeff k l := by
  unfold coeff
  rw [Nat.stirlingSecond_succ_succ (k+1) (l+1),Nat.factorial_succ]; ring

theorem expansion (k x : ℕ) : (∑ l∈Finset.range (k+1), coeff k l*x.choose l)=(x+1)^k := by
  induction k with
  | zero => simp [coeff, Nat.stirlingSecond_self]
  | succ k ih =>
    let a (i : ℕ) := (i+1)*coeff k i*x.choose i
    let c (i : ℕ) := (i+1)*coeff k i*x.choose (i+1)
    have shifted (i : ℕ) : coeff (k+1) (i+1)*x.choose (i+1)=a (i+1)+c i := by
      rw [next]; unfold a c; ring
    have one : coeff (k+1) 0*x.choose 0=a 0 := by simp [coeff, a, Nat.stirlingSecond_one_right]
    have far : a (k+1)=0 := by simp [a,outside (show k<k+1 by omega)]
    have join (i : ℕ) : a i+c i=(x+1)*(coeff k i*x.choose i) := by
      have e := Nat.add_one_mul_choose_eq x i
      rw [Nat.choose_succ_succ] at e
      unfold a c; nlinarith [congrArg (coeff k i * ·) e]
    calc _ = (∑ i∈Finset.range (k+1),(a (i+1)+c i))+a 0 := by
               rw [Finset.sum_range_succ']; simp_rw [shifted,one]
         _ = (∑ i∈Finset.range (k+1+1),a i)+(∑ i∈Finset.range (k+1),c i) := by
               rw [Finset.sum_range_succ' a,Finset.sum_add_distrib]; omega
         _ = ∑ i∈Finset.range (k+1),(a i+c i) := by rw [Finset.sum_range_succ,far,add_zero,Finset.sum_add_distrib]
         _ = (x+1)^(k+1) := by simp_rw [join]; rw [← Finset.mul_sum,ih,pow_succ']

end KaprekarMomentBasis
