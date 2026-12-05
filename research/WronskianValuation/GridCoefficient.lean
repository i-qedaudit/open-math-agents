import Mathlib

/-! Extract the coefficient at the top multidegree from a sum over a finite field. -/

namespace Wronskian
open Finset MvPolynomial

noncomputable def uniform {ι : Type*} [Fintype ι] (n : ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => n)

@[simp] theorem uniform_apply {ι : Type*} [Fintype ι] (n : ℕ) (i : ι) :
    uniform n i = n := rfl

theorem field_power_sum (K : Type*) [Field K] [Fintype K] :
    ∑ x : K, x^(Fintype.card K - 1) = -1 := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hn : Fintype.card K - 1 ≠ 0 := by omega
  calc
    (∑ x : K, x^(Fintype.card K - 1)) = ∑ x : K, if x = 0 then 0 else 1 := by
      apply sum_congr rfl
      intro x _
      split_ifs with hx
      · simp [hx, hn]
      · exact FiniteField.pow_card_sub_one_eq_one x hx
    _ = ((Fintype.card K - 1 : ℕ) : K) := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_one]
      congr 1
      rw [show univ.filter (fun x : K => ¬x=0) = univ.erase 0 by ext; simp]
      simp
    _ = -1 := by rw [Nat.cast_sub (by omega), FiniteField.cast_card_eq_zero]; simp

theorem exponent_below {R ι : Type*} [CommSemiring R] [Fintype ι] (P : MvPolynomial ι R)
    (n : ℕ) (hdeg : P.totalDegree ≤ Fintype.card ι * n) (d : ι →₀ ℕ)
    (hd : d ∈ P.support) (hne : d ≠ uniform n) : ∃ i, d i < n := by
  classical
  by_contra! hn
  obtain ⟨j, hj⟩ : ∃ j, n < d j := by
    by_contra! h
    apply hne
    ext i
    exact le_antisymm (h i) (hn i)
  have hlt := sum_lt_sum (s := (univ : Finset ι)) (f := fun _ => n) (g := fun i => d i)
    (fun i _ => hn i) ⟨j, mem_univ _, hj⟩
  have hle := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at hle
  exact not_lt_of_ge (hle.trans hdeg) (by simpa using hlt)

theorem grid_coefficient {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι K) (hdeg : P.totalDegree ≤ Fintype.card ι * (Fintype.card K - 1)) :
    (∑ x : ι → K, eval x P) = (-1)^Fintype.card ι * P.coeff (uniform (Fintype.card K - 1)) := by
  classical
  let n := Fintype.card K - 1
  let e : ι →₀ ℕ := uniform n
  calc
    (∑ x : ι → K, eval x P) = ∑ d ∈ P.support, ∑ x : ι → K, P.coeff d * ∏ i, x i^(d i) := by
      simp_rw [eval_eq']; rw [sum_comm]
    _ = ∑ d ∈ P.support, P.coeff d * ∏ i, (∑ t : K, t^(d i)) := by
      apply sum_congr rfl
      intro d _
      rw [← mul_sum, Fintype.prod_sum]
    _ = P.coeff e * ∏ i : ι, (∑ t : K, t^(e i)) := by
      apply sum_eq_single e
      · intro d hd hne
        obtain ⟨i, hi⟩ := exponent_below P n hdeg d hd hne
        rw [prod_eq_zero (mem_univ i) (FiniteField.sum_pow_lt_card_sub_one K _ hi), mul_zero]
      · intro he
        have hz : P.coeff e = 0 := by simpa [mem_support_iff] using he
        rw [hz, zero_mul]
    _ = _ := by simp [e, n, field_power_sum, mul_comm]

end Wronskian
