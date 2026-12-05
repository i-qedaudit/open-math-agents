import PinnedPath
import PinnedScaling

namespace Wronskian
open MvPolynomial Finset

noncomputable section

abbrev ArmPoly (r k : ℕ) := MvPolynomial (Fin r ⊕ Fin k) ℤ
def leftSteps (r k : ℕ) : List (ArmPoly r k) := List.ofFn (fun i : Fin r => X (Sum.inl i))
def rightSteps (r k : ℕ) : List (ArmPoly r k) := List.ofFn (fun i : Fin k => X (Sum.inr i))
def straightVand (r k : ℕ) : ArmPoly r k := vand (0 :: visit 0 (leftSteps r k ++ rightSteps r k))
def pinnedVand (r k : ℕ) : ArmPoly r k := vand ((0 :: visit 0 (leftSteps r k)) ++ visit 0 (rightSteps r k))

def armReverse (r k : ℕ) : Equiv.Perm (Fin r ⊕ Fin k) := Equiv.sumCongr Fin.revPerm (Equiv.refl _)
def armSign {r k : ℕ} : Fin r ⊕ Fin k → ℤ := Sum.elim (fun _ => -1) (fun _ => 1)

def armSubst (r k : ℕ) : ArmPoly r k →ₐ[ℤ] ArmPoly r k :=
  (scaleVariables armSign).comp (rename (armReverse r k))

theorem arm_subst_left (r k : ℕ) :
    (leftSteps r k).map (armSubst r k) = (leftSteps r k).reverse.map Neg.neg := by
  rw [leftSteps, List.map_ofFn, ← list_rev_ofFn, List.map_ofFn]
  congr 1
  funext i
  simp [armSubst, scaleVariables, armReverse, armSign]

theorem arm_subst_right (r k : ℕ) : (rightSteps r k).map (armSubst r k) = rightSteps r k := by
  rw [rightSteps, List.map_ofFn]
  congr 1
  funext i
  simp [armSubst, scaleVariables, armReverse, armSign]

theorem pin_polynomial (r k : ℕ) :
    pinnedVand r k = (-1:ArmPoly r k)^((r+1).choose 2) * armSubst r k (straightVand r k) := by
  have h := pinned_path_vand (leftSteps r k) (rightSteps r k)
  simp only [leftSteps, List.length_ofFn] at h
  rw [pinnedVand, straightVand]
  change _ = _ * (armSubst r k).toRingHom (vand _)
  rw [map_vand, List.map_cons, map_zero, map_visit, map_zero, List.map_append]
  change _ = _ * vand (0 :: visit 0 ((leftSteps r k).map (armSubst r k) ++ (rightSteps r k).map (armSubst r k)))
  rw [arm_subst_left, arm_subst_right]
  exact h

/-- Uniform coefficient of the Vandermonde with a reset between the two blocks. -/
theorem pin_coefficient (p r k : ℕ) :
    coeff (uniform p) (pinnedVand r k) =
      (-1:ℤ)^((r+1).choose 2+r*p) * coeff (uniform p) (straightVand r k) := by
  rw [pin_polynomial]
  have hc : (-1:ArmPoly r k)^((r+1).choose 2) = C ((-1:ℤ)^((r+1).choose 2)) := by simp
  rw [hc, coeff_C_mul]
  change _ * coeff _ (scaleVariables armSign (rename (armReverse r k) (straightVand r k))) = _
  rw [coeff_uniform_scale, coeff_uniform_rename]
  have hs : (∏ i : Fin r ⊕ Fin k, armSign i) = (-1:ℤ)^r := by
    rw [Fintype.prod_sum_type]
    simp [armSign]
  rw [hs, ← pow_mul, pow_add]
  ring

end
end Wronskian
