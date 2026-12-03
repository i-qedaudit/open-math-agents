import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5
import DescentSinglePole

/-! The exact dyadic descent step as a convergence test for its counting series. -/

namespace BSDDescentCriterion

open DescentSeries

noncomputable abbrev descentCount (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ) : ℕ :=
  Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

def comparison (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = a ∧
      (¬ Summable fun n : ℕ ↦ (descentCount E n : ℂ) * (((2 : ℂ) ^ a)⁻¹) ^ n) ∧
      (Summable fun n : ℕ ↦ (descentCount E n : ℂ) * (((2 : ℂ) ^ (a+1))⁻¹) ^ n)

theorem descent_has_tail (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hA : Finite (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range))
    (hB : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}) :
    ∃ b N : ℕ, Tail (descentCount E) b N :=
  OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.dyadic_product_stabilization hA hB

theorem first_level_finite_of_nonzero (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {n : ℕ} (hn : n ≠ 0) (hx : descentCount E n ≠ 0) :
    Finite (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) ∧
      Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let R (m : ℕ) := (nsmulAddMonoidHom m : E.Point →+ E.Point).range
  have hd : (R (2^(k+1))).index ≠ 0 := fun h ↦ hx (by
    change (R (2^(k+1))).index * _ = 0
    rw [h, zero_mul])
  have hs : Nat.card {x : E.tateShafarevich // (2 ^ (k+1) : ℕ) • x = 0} ≠ 0 :=
    fun h ↦ hx (by unfold descentCount; rw [h, mul_zero])
  have incl : R (2^(k+1)) ≤ R 2 := by
    rintro y ⟨v, rfl⟩
    refine ⟨(2^k : ℕ) • v, ?_⟩
    change 2 • ((2^k : ℕ) • v) = (2^(k+1) : ℕ) • v
    rw [← mul_smul, pow_succ']
  have hd1 : (R 2).index ≠ 0 := by
    intro hz
    have hv := AddSubgroup.index_dvd_of_le incl
    exact hd (Nat.eq_zero_of_zero_dvd (hz ▸ hv))
  have : Finite {x : E.tateShafarevich // (2^(k+1) : ℕ) • x = 0} :=
    Nat.finite_of_card_ne_zero hs
  refine ⟨Nat.finite_of_card_ne_zero hd1, ?_⟩
  let emb : {x : E.tateShafarevich // (2 : ℕ) • x = 0} →
      {x : E.tateShafarevich // (2^(k+1) : ℕ) • x = 0} :=
    fun x ↦ ⟨x.val, by rw [pow_succ, mul_smul, x.property, smul_zero]⟩
  apply Finite.of_injective emb
  intro x y he
  exact Subtype.ext (congrArg (fun v : {s : E.tateShafarevich // (2^(k+1) : ℕ) • s = 0} ↦ v.val) he)

theorem exact_assigned_step_iff_tests :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 ↔
      ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], comparison E := by
  constructor
  · intro original E hE
    obtain ⟨L, a, hL, horder, N, h⟩ := original E
    have tail : Tail (descentCount E) a N := h
    exact ⟨L, a, hL, horder, (exponent_iff_adjacent_tests tail a).mp rfl⟩
  · intro analytic E hE
    obtain ⟨L, a, hL, horder, hlo, hhi⟩ := analytic E
    obtain ⟨n, hn, hx⟩ := positive_level_of_divergence hlo
    obtain ⟨hA, hB⟩ := first_level_finite_of_nonzero E hn hx
    obtain ⟨b, N, htail⟩ := descent_has_tail E hA hB
    have heq : b = a := (exponent_iff_adjacent_tests htail a).mpr ⟨hlo, hhi⟩
    subst b
    exact ⟨L, a, hL, horder, N, htail⟩

theorem exact_assigned_step_iff_pole :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 ↔
      ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
        ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
          meromorphicOrderAt L 1 = a ∧ SinglePole (descentCount E) (pole a) := by
  constructor
  · intro original E hE
    obtain ⟨L, a, hL, horder, N, h⟩ := original E
    have tail : Tail (descentCount E) a N := h
    exact ⟨L, a, hL, horder, singlePole_of_tail tail⟩
  · intro analytic E hE
    obtain ⟨L, a, hL, horder, hspec⟩ := analytic E
    obtain ⟨n, hn, hx⟩ := positive_level_of_singlePole (pole_ne_zero a) hspec
    obtain ⟨hA, hB⟩ := first_level_finite_of_nonzero E hn hx
    obtain ⟨b, N, htail⟩ := descent_has_tail E hA hB
    have heq : b = a := (exponent_iff_singlePole htail a).mpr hspec
    subst b
    exact ⟨L, a, hL, horder, N, htail⟩

end BSDDescentCriterion

#print axioms BSDDescentCriterion.descent_has_tail
#print axioms BSDDescentCriterion.first_level_finite_of_nonzero
#print axioms BSDDescentCriterion.exact_assigned_step_iff_tests
#print axioms BSDDescentCriterion.exact_assigned_step_iff_pole
