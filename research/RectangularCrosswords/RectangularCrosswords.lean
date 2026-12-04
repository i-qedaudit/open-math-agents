import RectUpper
import RectConstruction

/-! The sharp maximum for rectangular grids with independently varying sides and entry length. -/
namespace RectangularCrosswords
open RectResidues RectGrid RectUpper RectConstruction
open WeakGrid (Board)

def scores (k h w : ℕ) : Set ℕ := {v | ∃ g : Board, Legal k h w g ∧ clues h w g=v}

theorem attained {k r c : ℕ} (er : Eligible k r) (ec : Eligible k c) :
    target k r c ∈ scores k (span k r) (span k c) := by
  obtain ⟨u,rfl⟩ : ∃ u, r=u+1 := ⟨r-1,by have := eligible_three er; omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, c=v+1 := ⟨c-1,by have := eligible_three ec; omega⟩
  refine ⟨grid k u v,grid_legal er.1 u v,?_⟩
  rw [grid_score er.1]
  obtain ⟨p,eq⟩ := Nat.exists_eq_add_of_le er.1
  rw [eq,target,show 2+p-1=p+1 by omega]
  unfold span
  ring

theorem greatest {k r c : ℕ} (er : Eligible k r) (ec : Eligible k c) :
    IsGreatest (scores k (span k r) (span k c)) (target k r c) := by
  refine ⟨attained er ec,?_⟩
  rintro v ⟨g,h,rfl⟩
  exact upper er ec h

/-- A formula involving the actual height and width. The indicated division is exact. -/
def formula (k h w : ℕ) : ℕ := 2*(h+1)*(w+1)/(k+1)+2*k-(h+w+4)

theorem side_formula {k : ℕ} (hk : 2 ≤ k) (r c : ℕ) :
    formula k (span k r) (span k c)=target k r c := by
  have product : 2*(span k r+1)*(span k c+1)=(2*(r+1)*(span k c+1))*(k+1) := by
    unfold span
    ring
  unfold formula
  rw [product,Nat.mul_div_cancel _ (Nat.succ_pos k)]
  have eq : 2*(r+1)*(span k c+1)+2*k=target k r c+(span k r+span k c+4) := by
    obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [target,show 2+p-1=p+1 by omega]
    unfold span
    ring
  omega

/-- Both side lengths are one below a multiple of k+1. Two-letter entries work from a,b=5. -/
theorem exact_rectangle {k a b : ℕ} (hk : 2 ≤ k) (ha : k+1 ≤ a) (hb : k+1 ≤ b)
    (edge : 3 ≤ k ∨ (5 ≤ a ∧ 5 ≤ b)) :
    IsGreatest (scores k ((k+1)*a-1) ((k+1)*b-1)) (formula k ((k+1)*a-1) ((k+1)*b-1)) := by
  have er : Eligible k (a-1) := ⟨hk,by omega,by omega⟩
  have ec : Eligible k (b-1) := ⟨hk,by omega,by omega⟩
  have size_eq (j : ℕ) (hj : 1 ≤ j) : span k (j-1)=(k+1)*j-1 := by
    have mul : (k+1)*(j-1)+(k+1)=(k+1)*j := by
      rw [←Nat.mul_succ]; congr 1; omega
    unfold span
    omega
  have g := greatest er ec
  rw [←side_formula hk,size_eq a (by omega),size_eq b (by omega)] at g
  exact g

theorem two_letter_example : IsGreatest (scores 2 14 20) 176 :=
  exact_rectangle (k:=2) (a:=5) (b:=7) (by decide) (by decide) (by decide) (by decide)

theorem four_letter_example : IsGreatest (scores 4 24 29) 251 :=
  exact_rectangle (k:=4) (a:=5) (b:=6) (by decide) (by decide) (by decide) (by decide)

end RectangularCrosswords
