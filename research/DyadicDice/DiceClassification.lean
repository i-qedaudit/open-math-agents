import DiceGeometry
import DiceDigits
import DiceLifting

namespace DiceValuation

open Polynomial FFL_A402341

/-- Congruence for the central coefficient, with arbitrary extra powers of two in the exponent. -/
theorem mixed_congruence (es : List ℕ) (k t : ℕ) :
    let D := 2^k * (t * spanWidth es)
    (2:ℤ)^(s D+k+1) ∣ (((dice es)^(2^(k+1)*t)).coeff D : ℤ) - ((2*D).choose D : ℤ) := by
  dsimp only
  have h := raised_coeff (raised_iterate (good_pow (good_dice es) t) k)
  have pol : ((castPoly (dice es^2))^t)^(2^k) = castPoly (dice es^(2^(k+1)*t)) := by
    simp only [castPoly_pow, ←pow_mul]
    congr 1
    ring
  rwa [pol,castPoly_coeff] at h

private theorem valuation_of_close {x D : ℕ}
    (h : (2:ℤ)^(s D+1) ∣ (x:ℤ) - ((2*D).choose D : ℤ)) :
    0 < x ∧ padicValNat 2 x = s D := by
  let b := (2*D).choose D
  have hb : b ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have vb : padicValNat 2 b = s D := v_central D
  have small : (2:ℤ)^(s D) ∣ (x:ℤ) := by
    have h₁ : (2:ℤ)^(s D) ∣ (b:ℤ) := dvd_central D
    have h₂ := dvd_add ((pow_dvd_pow (2:ℤ) (Nat.le_succ _)).trans h) h₁
    simpa [b] using h₂
  have large : ¬(2:ℤ)^(s D+1) ∣ (x:ℤ) := by
    intro big
    have bad : (2:ℤ)^(s D+1) ∣ (b:ℤ) := by simpa [b] using dvd_sub big h
    have nb : 2^(s D+1) ∣ b := by exact_mod_cast bad
    rw [←vb] at nb
    exact pow_succ_padicValNat_not_dvd hb nb
  have hx : x ≠ 0 := fun hz => large (by simp [hz])
  have lo : 2^(s D) ∣ x := by exact_mod_cast small
  have hi : ¬2^(s D+1) ∣ x := by exact_mod_cast large
  rw [padicValNat_dvd_iff_le hx] at lo hi
  omega

theorem mixed_valuation (es : List ℕ) (t : ℕ) :
    let D := t*spanWidth es
    let c := ((dice es)^(2*t)).coeff D
    0 < c ∧ padicValNat 2 c = s D := by
  apply valuation_of_close
  simpa using mixed_congruence es 0 t

/-- Exactly the positive power-of-two face counts satisfy the law at all even powers. -/
theorem classify_faces (b : ℕ) (hb : 0 < b) :
    (∀ t : ℕ, padicValNat 2 (((geom b)^(2*t)).coeff (t*(b-1))) = s (t*(b-1))) ↔
      ∃ e : ℕ, b = 2^e := by
  constructor
  · intro all
    apply (pair_criterion b hb).mp
    have one := all 1
    simpa [center_of_pair hb] using one
  · rintro ⟨e,rfl⟩ t
    simpa [dice,spanWidth] using (mixed_valuation [e] t).2

end DiceValuation
