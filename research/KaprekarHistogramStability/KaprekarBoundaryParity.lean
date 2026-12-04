import KaprekarBoundarySum

/-! Exactly two bases have cancellation at the first point below the uniform threshold. -/
namespace KaprekarBoundaryParity
open Finset KaprekarImageCodes KaprekarBoundarySum KaprekarLevelPolynomial KaprekarLevelFormula

private theorem twice (s : ℕ) : 2*(s*(s-1)/2)=s*(s-1) := by
  rw [← Finset.sum_range_id,Nat.mul_comm 2,Finset.sum_range_id_mul_two]

theorem even_correction {b : ℕ} (hb : 4≤b) (even : b%2=0) :
    2*correction b=((half b:ℤ)-2)*((half b:ℤ)-5) := by
  let s:=half b
  have se : 2≤ s := by dsimp [s,half]; omega
  have eq : rank b=half b := by unfold rank half; omega
  have h : (2:ℤ)*((s*(s-1)/2:ℕ):ℤ)=((s:ℤ)*((s-1:ℕ):ℤ)) := by exact_mod_cast twice s
  rw [Nat.cast_sub (by omega : 1≤ s),Nat.cast_one] at h
  rw [correction,if_pos eq]
  change 2*((↑(s*(s-1)/2):ℤ)-((↑((s-1)+2*(s-2)):ℤ)))=(_-2)*(_-5)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub (by omega : 1≤ s),Nat.cast_sub se]
  dsimp only [s] at h ⊢
  linarith

theorem odd_correction {b : ℕ} (hb : 4≤b) (odd : b%2=1) :
    correction b=5-3*(half b:ℤ) := by
  have s : 2≤half b := by unfold half; omega
  have eq : rank b≠half b := by unfold rank half; omega
  rw [correction,if_neg eq]
  push_cast [Nat.cast_sub (by omega : 1≤half b),Nat.cast_sub s]
  ring

theorem zero_iff {b : ℕ} (hb : 4≤b) : correction b=0 ↔ b=4 ∨ b=10 := by
  constructor
  · intro z
    by_cases even : b%2=0
    · have h:=even_correction hb even
      rw [z,mul_zero] at h
      rcases mul_eq_zero.mp h.symm with u|u <;> unfold half at u <;> omega
    · have h:=odd_correction hb (by omega)
      unfold half at h; omega
  · rintro (rfl|rfl) <;> decide

theorem boundary_agreement {b v : ℕ} (hb : 4≤b) (hv : 2≤v) :
    (levelPoly b v).eval ((v-2:ℕ):ℚ)=(formula b v v:ℚ) ↔ b=4 ∨ b=10 := by
  rw [← sub_eq_zero,first_discrepancy hb hv,Int.cast_eq_zero,zero_iff hb]

end KaprekarBoundaryParity
