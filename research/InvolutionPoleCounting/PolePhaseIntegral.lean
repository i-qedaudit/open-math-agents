import PolePhaseMesh
import PoleJacobiBracketing

/-! Integrated exponential level counts and the phase-volume bound for the whole finite chain. -/
namespace PolePhaseIntegral
open Real Finset MeasureTheory PolePhaseMesh PoleBlockQuantile

noncomputable def cell (v θ : ℝ) := if θ ≤ arccos (v/2) then (1:ℝ) else 0

private theorem cell_integrable (v : ℝ) : IntervalIntegrable (cell v) volume 0 π := by
  apply Antitone.intervalIntegrable
  intro a b hab
  unfold cell
  split_ifs <;> grind

theorem cell_integral (v : ℝ) : (∫ θ in (0:ℝ)..π, cell v θ) = π*fraction v := by
  have inside : arccos (v/2) ∈ Set.Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  change (∫ θ in (0:ℝ)..π, Set.indicator {x | x ≤ arccos (v/2)} (fun _ => (1:ℝ)) θ) = _
  rw [intervalIntegral.integral_indicator inside,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,mul_one,fraction]
  field_simp

private theorem threshold {θ : ℝ} (angle : θ ∈ Set.Ioo (0:ℝ) π) (b : ℝ) :
    θ ≤ arccos b ↔ b ≤ cos θ := by
  by_cases lo : b ≤ -1
  · rw [arccos_eq_pi.mpr lo]
    exact iff_of_true angle.2.le (lo.trans (neg_one_le_cos θ))
  by_cases hi : 1 ≤ b
  · rw [arccos_eq_zero.mpr hi]
    have c : cos θ < 1 := by
      simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) angle.2.le angle.1
    exact iff_of_false (not_le.mpr angle.1) (not_le.mpr (c.trans_le hi))
  constructor
  · intro h
    have c := cos_le_cos_of_nonneg_of_le_pi angle.1.le (arccos_le_pi b) h
    rwa [cos_arccos (by linarith) (by linarith)] at c
  · intro h
    exact (arccos_cos angle.1.le angle.2.le) ▸ arccos_le_arccos h

noncomputable def energy (B θ : ℝ) := B+2*cos θ
noncomputable def clipped (κ B θ : ℝ) := max 0 (log (energy B θ/κ))
noncomputable def mean (κ B : ℝ) := (∫ θ in (0:ℝ)..π, clipped κ B θ)/π

private theorem energy_pos {B : ℝ} (hb : 2 < B) (θ : ℝ) : 0 < energy B θ := by
  unfold energy
  linarith [neg_one_le_cos θ]

private theorem clipped_integrable {κ B : ℝ} (hk : 0 < κ) (hb : 2 < B) :
    IntervalIntegrable (clipped κ B) volume 0 π := by
  have cont : Continuous (fun θ => energy B θ/κ) := by unfold energy; fun_prop
  exact (continuous_const.max (cont.log (fun θ => (div_pos (energy_pos hb θ) hk).ne'))).intervalIntegrable _ _

private theorem pointwise {h κ B : ℝ} (M : ℕ) (hh : 0 < h) (hk : 0 < κ) (hb : 2 < B)
    (cap : B+2 ≤ height h κ M) {θ : ℝ} (angle : θ ∈ Set.Ioo (0:ℝ) π) :
    let S := ∑ j∈range M, cell (height h κ j-B) θ
    clipped κ B θ ≤ h*S ∧ h*S ≤ clipped κ B θ+h := by
  have cmp (j : ℕ) : θ ≤ arccos ((height h κ j-B)/2) ↔ height h κ j ≤ energy B θ := by
    rw [threshold angle]
    unfold energy
    constructor <;> intro p <;> linarith
  have top : energy B θ ≤ height h κ M := by unfold energy; linarith [cos_le_one θ]
  have bound := bounds M hh hk (energy_pos hb θ) top
  dsimp only at *
  rw [Finset.card_filter,Nat.cast_sum] at bound
  simpa only [cell,cmp,clipped,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using bound

theorem quadrature {h κ B : ℝ} (M : ℕ) (hh : 0 < h) (hk : 0 < κ) (hb : 2 < B)
    (cap : B+2 ≤ height h κ M) :
    |h*(∑ j∈range M, fraction (height h κ j-B)) - mean κ B| ≤ h := by
  let v (j : ℕ) := height h κ j-B
  let S (θ : ℝ) := ∑ j∈range M, cell (v j) θ
  have integ : IntervalIntegrable S volume 0 π := by
    have eqS : S = ∑ j∈range M, cell (v j) := by funext θ; simp [S,Finset.sum_apply]
    rw [eqS]
    exact IntervalIntegrable.sum _ (fun j _ => cell_integrable (v j))
  have lI := clipped_integrable hk hb
  have eq : (∫ θ in (0:ℝ)..π, h*S θ) = h*(∑ j∈range M, fraction (v j))*π := by
    rw [intervalIntegral.integral_const_mul]
    change h*(∫ θ in (0:ℝ)..π, ∑ j∈range M, cell (v j) θ) = _
    rw [intervalIntegral.integral_finsetSum (fun j _ => cell_integrable (v j))]
    simp_rw [cell_integral]
    rw [← Finset.mul_sum]
    ring
  have low := intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le lI (integ.const_mul h)
    (fun θ hθ => (pointwise M hh hk hb cap hθ).1)
  have high := intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le (integ.const_mul h)
    (lI.add (g:=fun _ => h) intervalIntegrable_const) (fun θ hθ => (pointwise M hh hk hb cap hθ).2)
  change (∫ θ in (0:ℝ)..π, clipped κ B θ) ≤ (∫ θ in (0:ℝ)..π, h*S θ) at low
  change (∫ θ in (0:ℝ)..π, h*S θ) ≤ ∫ θ in (0:ℝ)..π, clipped κ B θ+h at high
  rw [eq] at low high
  rw [intervalIntegral.integral_add lI intervalIntegrable_const,intervalIntegral.integral_const] at high
  simp only [sub_zero,smul_eq_mul] at high
  have left : mean κ B ≤ h*(∑ j∈range M, fraction (v j)) := (div_le_iff₀ pi_pos).mpr low
  have right : h*(∑ j∈range M, fraction (v j))-h ≤ mean κ B := (le_div_iff₀ pi_pos).mpr (by linarith)
  rw [abs_le]
  dsimp [v] at left right
  constructor <;> linarith

private theorem flatten (k l : ℕ) (f : ℕ → ℝ) :
    PoleCountingBlocks.inside k l f = ∑ j∈range (k*l),f j := by
  induction k with
  | zero => simp [PoleCountingBlocks.inside]
  | succ k ih =>
    rw [PoleCountingBlocks.inside,sum_range_succ,← PoleCountingBlocks.inside,ih,Nat.succ_mul,sum_range_add]

theorem chain_volume {h κ B : ℝ} (k l : ℕ) [NeZero l] (hh : 0 < h) (hk : 0 < κ) (hb : 2 < B)
    (cap : B+2 ≤ height h κ (k*l)) :
    |h*(sigNeg (PoleJacobiBracketing.chain k l (fun j => height h κ j-B)):ℝ) - mean κ B|
      ≤ h*((l:ℝ)+2*k+1) := by
  have inc : Monotone (fun j => height h κ j-B) := fun _ _ le => sub_le_sub_right (increasing hh hk le) B
  have fin := PoleJacobiBracketing.approximation k l inc
  rw [flatten] at fin
  have step := quadrature (k*l) hh hk hb cap
  have dist := abs_sub_le (h*(sigNeg (PoleJacobiBracketing.chain k l (fun j => height h κ j-B)):ℝ))
    (h*(∑ j∈range (k*l), fraction (height h κ j-B))) (mean κ B)
  rw [← mul_sub,abs_mul,abs_of_pos hh] at dist
  exact dist.trans ((add_le_add (mul_le_mul_of_nonneg_left fin hh.le) step).trans (by linarith))

end PolePhaseIntegral
