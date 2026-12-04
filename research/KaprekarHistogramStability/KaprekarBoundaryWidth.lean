import KaprekarBoundaryParity

/-! Least stabilization thresholds for all bases outside the two cancellation cases. -/
namespace KaprekarBoundaryWidth
open Polynomial KaprekarLevelPolynomial KaprekarLevelFormula KaprekarBoundaryParity

noncomputable def atWidth (b v m : ℕ) : ℚ := (levelPoly b v).eval ((m:ℚ)-2)
def agreesFrom (b v t : ℕ) := ∀ m, t≤ m → atWidth b v m=(formula b m v:ℚ)

theorem stable {v m : ℕ} (b : ℕ) (hv : 1≤v) (fit : v+1≤ m) :
    atWidth b v m=(formula b m v:ℚ) := by
  have e := polynomial_value (v:=v) (n:=m-2) (by omega) b
  rw [Nat.cast_sub (by omega : 2≤ m),Nat.cast_ofNat,show m-2+2=m by omega] at e
  exact e

theorem at_boundary {b v : ℕ} (hb : 4≤b) (hv : 2≤v) :
    atWidth b v v=(formula b v v:ℚ) ↔ b=4 ∨ b=10 := by
  have e:=boundary_agreement hb hv
  rw [Nat.cast_sub hv,Nat.cast_ofNat] at e
  exact e

theorem threshold {b v t : ℕ} (hb : 4≤b) (hv : 2≤v) (four : b≠4) (ten : b≠10) :
    agreesFrom b v t ↔ v+1≤t := by
  constructor
  · intro h
    by_contra! early
    exact ((at_boundary hb hv).mp (h v (by omega))).elim four ten
  · intro fit m hm
    exact stable b (by omega) (by omega)

theorem exceptional {b v : ℕ} (hb : b=4 ∨ b=10) (hv : 2≤v) : agreesFrom b v v := by
  intro m hm
  by_cases eq : v=m
  · subst m
    exact (at_boundary (by omega) hv).mpr hb
  · exact stable b (by omega) (by omega)

end KaprekarBoundaryWidth
