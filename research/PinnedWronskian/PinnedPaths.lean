import PinnedTheorem

namespace Wronskian
open Finset MvPolynomial

noncomputable section

/-- The two defining conditions of the contributing set in equation (3), with labels starting at zero. -/
def admissibleWord {m : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin (m+1))) : Prop :=
  σ 0 = 0 ∧ ∀ j ≤ m, j*p ≤ suffixDegree (m-j) σ

theorem insufficient_suffix (p r k : ℕ) (σ : Equiv.Perm (Fin (r+k+1)))
    (hlt : suffixDegree r σ < k*p) : operatorTerm p σ = 0 := by
  let P := ∏ i, (armPoint false r k i)^(σ i).val
  let G := gradeBy (armWeight (r:=r) (k:=k))
  have hd : (G P).natDegree ≤ suffixDegree r σ := by
    dsimp only [P, G]
    rw [map_prod]
    simp only [map_pow]
    apply (Polynomial.natDegree_prod_le ..).trans (sum_le_sum ?_)
    intro i _
    have hu := Nat.mul_le_mul_left (σ i).val (point_top r k i).1
    apply Polynomial.natDegree_pow_le.trans (hu.trans ?_)
    change (σ i).val * rowGrade r i ≤ if r < i.val then (σ i).val else 0
    by_cases hi : r < i.val <;> simp [rowGrade, hi]
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hlt)
  have h := coeff_of_grade (armWeight (r:=r) (k:=k)) P (uniform p) (k*p)
  change (G P).coeff (k*p)=0 at hz
  change coeff _ ((G P).coeff (k*p)) = _ at h
  rw [hz, coeff_zero, uniform_arm_weight, if_pos rfl] at h
  rw [← arm_term_identity]
  change _ * coeff _ P=0
  rw [← h, mul_zero]

theorem nonzero_outer_degree (p m : ℕ) (σ : Equiv.Perm (Fin (m+1))) (hσ : σ 0 ≠ 0) :
    operatorTerm p σ = 0 := by
  have h0 : armPoint false m 0 0 = 0 := by simp [armPoint, armRows]
  have he : (σ 0).val ≠ 0 := fun h => hσ (Fin.ext h)
  have hz : (∏ i, (armPoint false m 0 i)^(σ i).val) = 0 :=
    Finset.prod_eq_zero (mem_univ 0) (by rw [h0, zero_pow he])
  rw [← arm_term_identity p m 0 σ, hz, coeff_zero, mul_zero]

theorem inadmissible_term_zero {p m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (h : ¬ admissibleWord p σ) :
    operatorTerm p σ=0 := by
  by_cases he : σ 0 = 0
  · have hh : ¬ ∀ j ≤ m, j*p ≤ suffixDegree (m-j) σ := fun hs => h ⟨he,hs⟩
    push Not at hh
    obtain ⟨j,hj,hs⟩ := hh
    obtain ⟨r,hr⟩ : ∃ r, m=r+j := ⟨m-j, by omega⟩
    subst m
    rw [Nat.add_sub_cancel] at hs
    exact insufficient_suffix p r j σ hs
  · exact nonzero_outer_degree p m σ he

def pinnedPaths (p m k : ℕ) : Finset (Equiv.Perm (Fin (m+1))) := by
  classical exact univ.filter (fun σ => admissibleWord p σ ∧ suffixDegree (m-k) σ=k*p)

theorem sum_on_paths (p m k : ℕ) :
    (∑ σ ∈ pinnedPaths p m k, (Equiv.Perm.sign σ : ℤ) * operatorTerm p σ) = pinnedNumerator p m k := by
  classical
  simp only [pinnedPaths, pinnedNumerator, Finset.sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases h : admissibleWord p σ
  · simp [h]
  · simp [h, inadmissible_term_zero σ h]

/-- Equation (12), as a sum of normalized rational contributions on the actual admissible paths. -/
theorem pinned_path_conjecture (p k : ℕ) (hp : 0 < p) (hk : k ≤ 2*p-1) :
    (∑ σ ∈ pinnedPaths p (2*p-1) k,
      ((Equiv.Perm.sign σ : ℤ) * operatorTerm p σ : ℤ) / (monomialWronskian (2*p-1) : ℚ)) =
      (-1:ℚ)^((k+1).choose 2+k*p) * (operatorConstant p : ℚ) := by
  let D := monomialWronskian (2*p-1)
  have hn : D ≠ 0 := by dsimp [D]; rw [monomialWronskian_eq]; exact_mod_cast superfactorial_ne_zero _
  have h := (sum_on_paths p (2*p-1) k).trans (pin_numerator_value p k hp hk)
  have hc := congrArg (fun z : ℤ => (z:ℚ)) h
  push_cast [pinSign] at hc
  rw [← Finset.sum_div]
  apply (div_eq_iff (by exact_mod_cast hn : (D:ℚ) ≠ 0)).mpr
  push_cast
  dsimp [D]
  rw [hc]
  ring

end
end Wronskian
