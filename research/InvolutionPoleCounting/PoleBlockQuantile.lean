import PoleCountingBlocks
import PoleDirichletWaves

/-! The negative Dirichlet eigenvalues are an open mesh count for the arcsine symbol. -/
namespace PoleBlockQuantile
open Finset Real PoleDirichletWaves

noncomputable def fraction (v : ℝ) := arccos (v/2) / π

theorem band (v : ℝ) : fraction v ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (arccos_nonneg _) pi_pos.le
  · exact (div_le_one pi_pos).mpr (arccos_le_pi _)

theorem descending : Antitone fraction := fun _ _ h =>
  div_le_div_of_nonneg_right (arccos_le_arccos (by linarith)) pi_pos.le

private theorem threshold {a : ℝ} (ha : 0 < a) (hp : a < π) (b : ℝ) :
    b < cos a ↔ a < arccos b := by
  by_cases low : b ≤ -1
  · rw [arccos_eq_pi.mpr low]
    exact iff_of_true (lt_of_le_of_lt low (by simpa using cos_lt_cos_of_nonneg_of_le_pi ha.le (le_refl π) hp)) hp
  by_cases high : 1 ≤ b
  · rw [arccos_eq_zero.mpr high]
    exact iff_of_false (not_lt.mpr ((cos_le_one a).trans high)) (not_lt.mpr ha.le)
  have b1 : b ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ca : cos a ∈ Set.Icc (-1:ℝ) 1 := ⟨neg_one_le_cos a,cos_le_one a⟩
  rw [← arccos_cos ha.le hp.le] at ⊢
  rw [cos_arccos ca.1 ca.2]
  constructor
  · intro h; exact arccos_lt_arccos b1.1 h ca.2
  · intro h
    by_contra! hb
    exact h.not_ge (arccos_le_arccos hb)

theorem sign_iff {n : ℕ} (k : Fin n) (v : ℝ) :
    eigenvalue n k.val v < 0 ↔
      ((k.rev.val+1:ℕ):ℝ) < ((n:ℝ)+1)*fraction v := by
  have hsum : k.rev.val + k.val + 1 = n := by rw [Fin.val_rev]; omega
  have rsum : (k.rev.val:ℝ) + (k.val:ℝ) + 1 = n := by exact_mod_cast hsum
  have hp : 0 < (n:ℝ)+1 := by positivity
  have complement : angle n k.val = π-angle n k.rev.val := by
    unfold angle
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*π) rsum]
  rw [eigenvalue,complement,Real.cos_pi_sub]
  have hx := angle_bounds k.rev.isLt
  calc v + 2 * -cos (angle n k.rev.val) < 0 ↔ v/2 < cos (angle n k.rev.val) := by constructor <;> intro h <;> linarith
    _ ↔ angle n k.rev.val < arccos (v/2) := threshold hx.1 hx.2 _
    _ ↔ _ := by
      unfold angle fraction
      rw [div_lt_iff₀ hp,← mul_div_assoc,lt_div_iff₀ pi_pos]
      push_cast
      rw [mul_comm (arccos _)]

theorem count (n : ℕ) (v : ℝ) :
    {k : Fin n | eigenvalue n k.val v < 0}.ncard = PoleCountingBlocks.lattice n (fraction v) := by
  classical
  have eq : {k : Fin n | eigenvalue n k.val v < 0} =
      (↑(univ.filter (fun k : Fin n => eigenvalue n k.val v < 0)) : Set (Fin n)) := by ext; simp
  rw [eq,Set.ncard_coe_finset,PoleCountingBlocks.lattice]
  apply Finset.card_bij (fun k _ => k.rev.val)
  · intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr k.rev.isLt,(sign_iff k v).mp (mem_filter.mp hk).2⟩
  · intro i _ j _ eq
    have same : i.rev = j.rev := Fin.ext eq
    simpa using congrArg Fin.rev same
  · intro j hj
    obtain ⟨h,p⟩ := mem_filter.mp hj
    let i : Fin n := ⟨j,mem_range.mp h⟩
    refine ⟨i.rev, mem_filter.mpr ⟨mem_univ _,(sign_iff i.rev v).mpr ?_⟩,by simp [i]⟩
    simpa [i] using p

theorem error (n : ℕ) (v : ℝ) :
    |({k : Fin n | eigenvalue n k.val v < 0}.ncard:ℝ) - n*fraction v| ≤ 1 := by
  rw [count]
  exact PoleCountingBlocks.lattice_error n (band v).1 (band v).2

end PoleBlockQuantile
