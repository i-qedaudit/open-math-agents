import FerlandThick
import FerlandThin

/-! An exact family in Ferland's rectangular Question 4 under all three structure rules. -/
namespace FerlandRectangles
open FerlandBounds RectGrid
open WeakGrid (Board transpose)

theorem transpose_clues (h w : ℕ) (g : Board) : clues w h (transpose g)=clues h w g := Nat.add_comm _ _

theorem construction (a b : ℕ) : ∃ g : Board, Rules (side (a+1)) (side (b+1)) g ∧
    clues (side (a+1)) (side (b+1)) g=target (a+1) (b+1) := by
  cases a with
  | zero => exact ⟨FerlandThin.grid b,FerlandThin.thin_rules b,FerlandThin.thin_score b⟩
  | succ r =>
    cases b with
    | zero =>
      refine ⟨transpose (FerlandThin.grid (r+1)),rules_transpose (FerlandThin.thin_rules (r+1)),?_⟩
      rw [transpose_clues]
      change clues 6 (FerlandMarks.width (r+1)) _=_
      rw [FerlandThin.thin_score]
      exact Nat.add_comm _ _
    | succ c => exact ⟨FerlandThick.grid r c,FerlandThick.thick_rules r c,FerlandThick.thick_score r c⟩

theorem greatest {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsGreatest (scores (side a) (side b)) (target a b) := by
  obtain ⟨u,rfl⟩ : ∃ u, a=u+1 := ⟨a-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, b=v+1 := ⟨b-1,by omega⟩
  obtain ⟨g,ok,score⟩ := construction u v
  refine ⟨⟨g,ok,score⟩,?_⟩
  rintro n ⟨G,valid,rfl⟩
  exact upper valid.three

theorem target_formula (a b : ℕ) : target a b=(side a*side b-side a-side b)/2 := by
  have eq : 2*target a b+side a+side b=side a*side b := by unfold target side; ring
  omega

/-- A clue is a maximal white run. Both independent dimensions are 2 modulo 4. -/
theorem exact_rectangle {h w : ℕ} (hh : 6 ≤ h) (hw : 6 ≤ w) (rh : h%4=2) (rw : w%4=2) :
    IsGreatest (scores h w) ((h*w-h-w)/2) := by
  have hr : side (h/4)=h := by unfold side; omega
  have wc : side (w/4)=w := by unfold side; omega
  have thm := greatest (a:=h/4) (b:=w/4) (by omega) (by omega)
  rwa [target_formula,hr,wc] at thm

theorem six_by_ten : IsGreatest (scores 6 10) 22 :=
  exact_rectangle (by decide) (by decide) (by decide) (by decide)

theorem ten_by_fourteen : IsGreatest (scores 10 14) 58 :=
  exact_rectangle (by decide) (by decide) (by decide) (by decide)

theorem fourteen_by_twenty_two : IsGreatest (scores 14 22) 136 :=
  exact_rectangle (by decide) (by decide) (by decide) (by decide)

end FerlandRectangles
