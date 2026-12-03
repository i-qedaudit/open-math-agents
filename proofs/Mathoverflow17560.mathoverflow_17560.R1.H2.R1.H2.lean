import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-!
# Rational independence in the four-exponentials specialization

Distinct primes have independent logarithms over the rationals. Exponentiating
an integer relation and taking the valuation at each input prime recovers
its coefficient. Multiplication of all logarithms by a common nonzero real
number preserves this independence, including when the resulting powers
are natural numbers. The valuation argument extends the three-prime case
from the merged proof of the variant with base five.
-/

namespace PrimeLogIndependence

private theorem prime_valuation (p q : ℕ) [Fact p.Prime] (hq : q.Prime) :
    padicValRat p (q : ℚ) = if p=q then 1 else 0 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [padicValRat.of_nat]
  split_ifs with h
  · subst q
    simp
  · simp [padicValNat_primes h]

private theorem valuation_product {ι : Type*} (p : ℕ) [Fact p.Prime] (z : ι → ℚ)
    (s : Finset ι) (hn : ∀ j ∈ s, z j ≠ 0) :
    padicValRat p (∏ j ∈ s, z j) = ∑ j ∈ s, padicValRat p (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have nz (j : ι) (hj : j∈t) := hn j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha,Finset.sum_insert ha,padicValRat.mul (hn a (by simp))
      (Finset.prod_ne_zero_iff.mpr nz),ih nz]

/-- The logarithms of any finite family of distinct primes are rationally
linearly independent in the complex plane. Exponentiating after clearing
denominators gives a rational product whose prime valuations read off the
coefficients. -/
theorem log_primes_independent {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (inj : Function.Injective p) :
    LinearIndependent ℚ (fun j => (Real.log (p j) : ℂ)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have hz (j : ι) : (p j : ℚ) ≠ 0 := by exact_mod_cast (hp j).ne_zero
  have hex (j : ι) : Complex.exp (Real.log (p j) : ℂ) = (p j : ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log (by exact_mod_cast (hp j).pos)]
    rfl
  have he := congrArg Complex.exp hf
  have hc : (∏ j, (p j : ℂ) ^ f j) = 1 := by
    simpa only [Complex.exp_sum,zsmul_eq_mul,Complex.exp_int_mul,hex,Complex.exp_zero] using he
  have hr : (∏ j, (p j : ℚ) ^ f j) = 1 := by
    apply Rat.cast_injective (α:=ℂ)
    push_cast
    exact hc
  let : Fact (p i).Prime := ⟨hp i⟩
  have hv := congrArg (padicValRat (p i)) hr
  rw [valuation_product (p i) (fun j => (p j : ℚ) ^ f j) Finset.univ
    (fun j _ => zpow_ne_zero _ (hz j)), padicValRat.one] at hv
  have val (j : ι) : padicValRat (p i) ((p j : ℚ) ^ f j) =
      if i=j then f j else 0 := by
    rw [padicValRat.zpow,prime_valuation (p i) (p j) (hp j)]
    by_cases h : i=j
    · simp [h]
    · have ne : p i≠p j := fun eq => h (inj eq)
      simp [h,ne]
  simpa only [val,Finset.sum_ite_eq,Finset.mem_univ,if_true] using hv

theorem one_irrational_independent {x : ℝ} (hx : Irrational x) :
    LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := by
  apply (LinearIndependent.pair_iff' one_ne_zero).mpr
  intro q hq
  apply hx
  refine ⟨q,?_⟩
  simpa [Algebra.smul_def] using congrArg Complex.re hq


/-- If a common nonzero real power of a family of distinct primes takes
integer values, the logarithms of those output integers remain independent. -/
theorem log_power_values_independent {ι : Type*} [Fintype ι] (p m : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (inj : Function.Injective p)
    {x : ℝ} (hx : x ≠ 0) (hm : ∀ j, (p j : ℝ)^x=m j) :
    LinearIndependent ℚ (fun j => (Real.log (m j) : ℂ)) := by
  have hl (j : ι) : (Real.log (m j) : ℂ)=(x:ℂ)*(Real.log (p j):ℂ) := by
    rw [← hm j,Real.log_rpow (by exact_mod_cast (hp j).pos),Complex.ofReal_mul]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : (x:ℂ) * (∑ j, c j • (Real.log (p j) : ℂ)) = 0 := by
    rw [Finset.mul_sum]
    calc ∑ j, (x:ℂ)*(c j • (Real.log (p j) : ℂ)) =
          ∑ j, c j • (Real.log (m j) : ℂ) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hl j]
            simp [Algebra.smul_def,mul_left_comm]
         _ = 0 := hc
  exact Fintype.linearIndependent_iff.mp (log_primes_independent p hp inj) c
    ((mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hx)) i

end PrimeLogIndependence

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H2 := by
  intro x hx
  refine ⟨PrimeLogIndependence.one_irrational_independent hx,?_⟩
  let p : Fin 2 → ℕ := ![2,3]
  have hp : ∀ j, (p j).Prime := by decide
  have hinj : Function.Injective p := by decide
  have h := PrimeLogIndependence.log_primes_independent p hp hinj
  have he : (fun j => (Real.log (p j) : ℂ)) = ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
    funext j
    fin_cases j <;> norm_num [p]
  rwa [he] at h
