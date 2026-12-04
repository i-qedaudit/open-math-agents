import Mathlib

/-! Explicit distinct standing waves in a constant block with two Dirichlet endpoints. -/
namespace PoleDirichletWaves
open Real

noncomputable def angle (n k : ℕ) : ℝ := ((k:ℝ)+1)*π/((n:ℝ)+1)
noncomputable def wave (n k : ℕ) (i : Fin n) := Real.sin (((i.val:ℝ)+1)*angle n k)
noncomputable def eigenvalue (n k : ℕ) (v : ℝ) := v + 2*Real.cos (angle n k)

def padded {n : ℕ} (u : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j ≤ n then u ⟨j-1,by omega⟩ else 0

def row {n : ℕ} (v : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  padded u i.val + v*u i + padded u (i.val+2)

theorem angle_bounds {n k : ℕ} (hk : k < n) : 0 < angle n k ∧ angle n k < π := by
  have kn : (k:ℝ) < n := by exact_mod_cast hk
  constructor
  · unfold angle; positivity
  · unfold angle
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr kn) Real.pi_pos]

theorem extended {n k j : ℕ} (reach : j ≤ n+1) : padded (wave n k) j = Real.sin ((j:ℝ)*angle n k) := by
  unfold padded
  split_ifs with available
  · have hj := available.1
    simp [wave,Nat.cast_sub (show 1 ≤ j by omega)]
  · rcases (show j=0 ∨ j=n+1 by omega) with rfl|rfl
    · simp
    · rw [angle,Nat.cast_add_one,show ((n:ℝ)+1)*(((k:ℝ)+1)*π/((n:ℝ)+1))=(k+1:ℕ)*π by push_cast; field_simp]
      exact (Real.sin_nat_mul_pi _).symm

theorem eigenfunction {n : ℕ} (k : ℕ) (v : ℝ) (i : Fin n) :
    row v (wave n k) i = eigenvalue n k v * wave n k i := by
  unfold row
  rw [extended (by omega),extended (by omega)]
  unfold wave eigenvalue
  push_cast
  let t := angle n k
  change Real.sin ((i.val:ℝ)*t) + v*Real.sin (((i.val:ℝ)+1)*t) +
    Real.sin (((i.val:ℝ)+2)*t) = (v+2*Real.cos t)*Real.sin (((i.val:ℝ)+1)*t)
  rw [show (i.val:ℝ)*t=((i.val:ℝ)+1)*t-t by ring,
    show ((i.val:ℝ)+2)*t=((i.val:ℝ)+1)*t+t by ring,Real.sin_add,Real.sin_sub]
  ring

theorem nonzero {n k : ℕ} (hk : k < n) : wave n k ≠ 0 := by
  intro h
  have eq := congrFun h (⟨0,by omega⟩:Fin n)
  have pos := Real.sin_pos_of_pos_of_lt_pi (angle_bounds hk).1 (angle_bounds hk).2
  simp [wave,pos.ne'] at eq

theorem strict {n i j : ℕ} (ij : i < j) (jn : j < n) (v : ℝ) :
    eigenvalue n j v < eigenvalue n i v := by
  have pi := (angle_bounds (ij.trans jn)).1
  have pj := (angle_bounds jn).2
  have lt : angle n i < angle n j := by
    unfold angle
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast Nat.succ_lt_succ ij
  have smaller := Real.cos_lt_cos_of_nonneg_of_le_pi pi.le pj.le lt
  unfold eigenvalue; linarith

end PoleDirichletWaves
