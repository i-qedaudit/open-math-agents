import PoleInertiaBounds

/-! Additivity of the negative index for a finite family of real quadratic forms. -/
namespace PoleBlockSum
open Module Finset

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

noncomputable def apart (Q : I → QuadraticForm ℝ V) : QuadraticForm ℝ (I → V) :=
  ∑ a, (Q a).comp (LinearMap.proj a)

theorem apart_apply (Q : I → QuadraticForm ℝ V) (x : I → V) :
    apart Q x = ∑ a, Q a (x a) := by
  simp [apart]

private theorem count_indicator {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    {i | p i}.ncard = ∑ i, if p i then (1:ℕ) else 0 := by
  have eq : {i | p i} = (↑(univ.filter p) : Set A) := by ext; simp
  rw [eq,Set.ncard_coe_finset,Finset.card_filter]

theorem index [FiniteDimensional ℝ V] (Q : I → QuadraticForm ℝ V) : sigNeg (apart Q) = ∑ a, sigNeg (Q a) := by
  classical
  choose w h using fun a => (Q a).equivalent_weightedSumSquares
  let e (a : I) := (h a).some
  let flat : (I → V) ≃ₗ[ℝ] (I × Fin (finrank ℝ V) → ℝ) :=
    { toFun := fun x p => (e p.1) (x p.1) p.2
      invFun := fun y a => (e a).symm (fun j => y (a,j))
      left_inv := by intro x; funext a; exact (e a).symm_apply_apply (x a)
      right_inv := by
        intro x; funext p
        exact congrFun ((e p.1).apply_symm_apply (fun j => x (p.1,j))) p.2
      map_add' := by intro x y; funext p; change (e p.1) (x p.1 + y p.1) p.2 = _; rw [map_add]; rfl
      map_smul' := by intro c x; funext p; change (e p.1) (c • x p.1) p.2 = _; rw [map_smul]; rfl }
  let weights (p : I × Fin (finrank ℝ V)) := w p.1 p.2
  have total : (apart Q).Equivalent (QuadraticMap.weightedSumSquares ℝ weights) := by
    refine ⟨{ toLinearEquiv := flat, map_app' := ?_ }⟩
    intro x
    rw [QuadraticMap.weightedSumSquares_apply,Fintype.sum_prod_type,apart_apply]
    apply sum_congr rfl
    intro a _
    simpa only [QuadraticMap.weightedSumSquares_apply,flat,weights] using (e a).map_app (x a)
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares total]
  simp_rw [fun a => QuadraticForm.sigNeg_of_equiv_weightedSumSquares (h a)]
  simp only [count_indicator,Fintype.sum_prod_type,weights]

end PoleBlockSum
