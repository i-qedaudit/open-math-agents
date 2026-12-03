import OMAStatements.S_oeis_a349246

/-!
# Consecutive gaps of the quaternary subform

Let Q be the set of x⁴ + 2y⁴ + 4z⁴ + t(t+1). Eighth powers 0 and 1
already handle n unless both n and n−1 are missing from Q. The two steps
concern the distribution of these consecutive gaps modulo 5, where
fourth powers take only the values 0 and 1.

Outside residue 1, H1 classifies the gap endpoints by five explicit
integers. In residue 1, H2 asks for the single translate 2⁸ + Q with
one explicit exception. The witnesses below repair all six exceptional
integers, giving w ≤ 3 everywhere if both steps hold. The upper bound
would be sharp: every representation of 26186 uses w = 3.
-/

-- Credit: @i-qedaudit

namespace OMA.R_oeis_a349246_R2

def H1 : Prop := ∀ n : ℕ,
  let shift : ℕ → Prop := fun s => ∃ x y z t : ℕ, s + (x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = n
  ¬ shift 0 → ¬ shift 1 → n % 5 ≠ 1 →
    n ∈ ({675, 915, 1937, 2025, 3755} : Finset ℕ)

def H2 : Prop := ∀ n : ℕ,
  let shift : ℕ → Prop := fun s => ∃ x y z t : ℕ, s + (x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = n
  ¬ shift 0 → ¬ shift 1 → n % 5 = 1 → n = 26186 ∨ shift 256

private lemma repair_five {n : ℕ}
    (h : n ∈ ({675, 915, 1937, 2025, 3755} : Finset ℕ)) :
    ∃ x y z t : ℕ, 256 + (x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, 1, 2, 16, by decide +kernel⟩
  · exact ⟨3, 4, 2, 1, by decide +kernel⟩
  · exact ⟨5, 0, 0, 32, by decide +kernel⟩
  · exact ⟨3, 2, 3, 36, by decide +kernel⟩
  · exact ⟨3, 3, 2, 56, by decide +kernel⟩

theorem three_suffice (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∃ w ≤ 3, ∃ x y z t : ℕ, w^8 + (x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = n := by
  let shift : ℕ → Prop := fun s => ∃ x y z t : ℕ, s + (x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = n
  change ∃ w ≤ 3, shift (w^8)
  by_cases zero : shift 0
  · exact ⟨0, by decide, by simpa using zero⟩
  by_cases one : shift 1
  · exact ⟨1, by decide, by simpa using one⟩
  by_cases residue : n % 5 = 1
  · rcases h₂ n zero one residue with rfl | shifted
    · exact ⟨3, by decide, 3, 5, 6, 114, by decide +kernel⟩
    · exact ⟨2, by decide, shifted⟩
  · exact ⟨2, by decide, repair_five (h₁ n zero one residue)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349246.main := by
  intro h₁ h₂ n
  obtain ⟨w, _, x, y, z, t, h⟩ := three_suffice h₁ h₂ n
  refine ⟨w, x, y, z, t, ?_⟩
  simpa only [Nat.add_assoc] using h

private lemma forces_square (n w x y z t : ℕ) (h : w^8 + (x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = n) :
    let a := w^8 + x^4 + 2*y^4 + 4*z^4
    a ≤ n ∧ (4*(n-a)+1).sqrt ^ 2 = 4*(n-a)+1 := by
  dsimp only
  have h1 : n = w^8+x^4+2*y^4+4*z^4 + t*(t+1) := by omega
  rw [h1]
  simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and]
  have ht : 4*(t*(t+1))+1 = (2*t+1)^2 := by ring
  rw [ht, Nat.sqrt_eq']

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem finite_obstruction : ∀ (w : Fin 3) (x : Fin 13) (y : Fin 11) (z : Fin 9),
    let a := (w:ℕ)^8 + (x:ℕ)^4 + 2*(y:ℕ)^4 + 4*(z:ℕ)^4
    ¬ (a ≤ 26186 ∧ (4*(26186-a)+1).sqrt ^ 2 = 4*(26186-a)+1) := by
  decide +kernel

theorem at_least_three {w x y z t : ℕ} (h : w^8+(x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = 26186) : 3 ≤ w := by
  by_contra! hw
  have h' := h
  have hx : x < 13 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have hy : y < 11 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have hz : z < 9 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  exact finite_obstruction ⟨w,hw⟩ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ (forces_square _ _ _ _ _ _ h)

theorem forced_three {w x y z t : ℕ} (h : w^8+(x^4 + 2*y^4 + 4*z^4 + t*(t+1)) = 26186) : w = 3 := by
  have lo := at_least_three h
  by_contra! hn
  have hi : 4 ≤ w := by omega
  have hpow := Nat.pow_le_pow_left hi 8
  omega

end OMA.R_oeis_a349246_R2
