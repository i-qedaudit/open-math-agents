import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic

/-! Bounds on finite negative inertia under coefficient ordering and cutting a coordinate subspace. -/
namespace PoleInertiaBounds
open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem monotone (P Q : QuadraticForm ℝ V) (order : ∀ x, P x ≤ Q x) : sigNeg Q ≤ sigNeg P := by
  obtain ⟨S,r,neg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  rw [← r]
  apply le_sigNeg_of_negDef
  intro x nonzero
  have h := neg x nonzero
  change 0 < -(Q x.val) at h
  change 0 < -(P x.val)
  linarith [order x.val]

theorem cut (P Q : QuadraticForm ℝ V) (W : Submodule ℝ V) (same : ∀ x∈W, P x = Q x) :
    sigNeg P ≤ sigNeg Q + (finrank ℝ V - finrank ℝ W) := by
  obtain ⟨S,dim,neg⟩ := exists_finrank_eq_sigNeg_and_negDef P
  have remains : ((-Q).restrict (S ⊓ W)).PosDef := by
    intro x nz
    let y : S := ⟨x.val,x.property.1⟩
    have yn : y ≠ 0 := fun h => nz (Subtype.ext (congrArg (fun z : S => (z:V)) h))
    have hn := neg y yn
    change 0 < -(P x.val) at hn
    change 0 < -(Q x.val)
    rw [← same x.val x.property.2]
    exact hn
  have low := le_sigNeg_of_negDef Q remains
  have cap := (S ⊔ W).finrank_le
  have sum := S.finrank_sup_add_finrank_inf_eq W
  omega

theorem cut_reverse (P Q : QuadraticForm ℝ V) (W : Submodule ℝ V) (same : ∀ x∈W, P x = Q x) :
    sigNeg Q ≤ sigNeg P + (finrank ℝ V - finrank ℝ W) :=
  cut Q P W (fun x hx => (same x hx).symm)

end PoleInertiaBounds
