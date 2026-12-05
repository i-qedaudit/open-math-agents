import PinSelection
import PinSigns

namespace Wronskian
open Finset MvPolynomial

noncomputable section

/-- Numerator of the signed sum over permutations returning to degree zero after k derivatives. -/
def pinnedNumerator (p m k : ℕ) : ℤ :=
  ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin (m+1)))).filter
      (fun σ => suffixDegree (m-k) σ = k*p),
    (Equiv.Perm.sign σ : ℤ)*operatorTerm p σ

theorem arm_alternant (cut : Bool) (p r k : ℕ) :
    (p.factorial:ℤ)^(r+k) * coeff (uniform p) (vand (armRows cut r k)) =
      ∑ σ : Equiv.Perm (Fin (r+k+1)), (Equiv.Perm.sign σ : ℤ) *
        ((p.factorial:ℤ)^(r+k) * coeff (uniform p) (∏ i, (armPoint cut r k i)^(σ i).val)) := by
  rw [armRows_det, coeff_sum, mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [coeff_C_mul]
  ring

theorem straight_operator_sum (p r k : ℕ) :
    (p.factorial:ℤ)^(r+k) * coeff (uniform p) (straightVand r k) = nestedAlternant p (r+k) := by
  have h := arm_alternant false p r k
  rw [armRows_straight] at h
  simpa only [straightVand, arm_term_identity, nestedAlternant, operatorTerm] using h

theorem cut_operator_sum (p r k : ℕ) :
    (p.factorial:ℤ)^(r+k) * coeff (uniform p) (pinnedVand r k) = pinnedNumerator p (r+k) k := by
  change (p.factorial:ℤ)^(r+k) * coeff _ (vand (armRows true r k)) = _
  rw [arm_alternant, pinnedNumerator, Finset.sum_filter, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro σ _
  rw [pin_selects_word]
  split_ifs
  · rw [arm_term_identity]
  · simp

theorem operator_pin_sign (p r k : ℕ) :
    pinnedNumerator p (r+k) k = pinSign p r * nestedAlternant p (r+k) := by
  rw [← cut_operator_sum, ← straight_operator_sum, pin_coefficient, pinSign]
  ring

theorem pin_numerator_value (p k : ℕ) (hp : 0 < p) (hk : k ≤ 2*p-1) :
    pinnedNumerator p (2*p-1) k = monomialWronskian (2*p-1) * (pinSign p k * operatorConstant p) := by
  let r := 2*p-1-k
  have hr : r+k=2*p-1 := by dsimp [r]; omega
  have h := operator_pin_sign p r k
  rw [hr, sign_complement p r k (by omega), ← operator_identity p hp] at h
  rw [h, monomialWronskian_eq, operatorConstant_eq p hp, show 2*p-1+1=2*p by omega]
  ring

/-- Conjecture 6.2 of Shah and Kiselev, including the two unconstrained endpoints. -/
theorem conjecture_6_2 (p k : ℕ) (hp : 0 < p) (hk : k ≤ 2*p-1) :
    pinnedNumerator p (2*p-1) k / monomialWronskian (2*p-1) =
      (-1:ℤ)^((k+1).choose 2+k*p) * operatorConstant p := by
  rw [pin_numerator_value p k hp hk, Int.mul_ediv_cancel_left _ (by
    rw [monomialWronskian_eq]; exact_mod_cast superfactorial_ne_zero _)]
  rfl

end
end Wronskian
