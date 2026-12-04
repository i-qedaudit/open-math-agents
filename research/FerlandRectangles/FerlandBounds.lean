import RectGrid
import FerlandWalks

/-! Ferland's three structure rules on finite rectangular boards and the clue bound. -/
namespace FerlandBounds
open Finset FerlandWalks RectGrid
open WeakGrid (Board transpose)
open WeakLines (count)

def side (a : ℕ) := 4*a+2
def target (a b : ℕ) := side a*b+side b*a

def cell (h w : ℕ) (g : Board) (p : Point) : Prop := p.1<h ∧ p.2<w ∧ g p.1 p.2=true

def Symmetric (h w : ℕ) (g : Board) : Prop := ∀ i<h, ∀ j<w, g (h-1-i) (w-1-j)=g i j

structure Rules (h w : ℕ) (g : Board) : Prop where
  three : Legal 3 h w g
  turn : Symmetric h w g
  connected : Connected (cell h w g)

def scores (h w : ℕ) : Set ℕ := {s | ∃ g : Board, Rules h w g ∧ clues h w g=s}

theorem rules_transpose {h w : ℕ} {g : Board} (ok : Rules h w g) : Rules w h (transpose g) := by
  refine ⟨legal_transpose ok.three,fun j hj i hi => ok.turn i hi j hj,?_⟩
  intro p q hp hq
  have swap (x : Point) (hx : cell w h (transpose g) x) : cell h w g x.swap := ⟨hx.2.1,hx.1,hx.2.2⟩
  have back (x : Point) (hx : cell h w g x) : cell w h (transpose g) x.swap := ⟨hx.2.1,hx.1,hx.2.2⟩
  exact (ok.connected _ _ (swap p hp) (swap q hq)).map Prod.swap back (fun _ _ => adjacent_swap)

theorem line_bound {t : ℕ} {w : WeakLines.Line} (h : RectLines.Minimum 3 (side t) w) :
    count (side t) w ≤ t := by
  by_contra! bad
  obtain ⟨f,mem,order⟩ := RectLines.ordered h
  have endpt := (h _ (mem t bad)).1
  have distance := order 0 t (by omega)
  simp only [Nat.zero_add] at distance
  unfold side at endpt
  omega

theorem upper {a b : ℕ} {g : Board} (h : Legal 3 (side a) (side b) g) :
    clues (side a) (side b) g ≤ target a b := by
  have bound {x y : ℕ} {G : Board} (valid : Legal 3 (side x) (side y) G) :
      rowScore (side x) (side y) G ≤ side x*y := by
    unfold rowScore
    calc
      _ ≤ ∑ _i ∈ range (side x), y := sum_le_sum (fun i hi => line_bound (valid.1 i (mem_range.mp hi)))
      _ = _ := by simp
  exact Nat.add_le_add (bound h) (bound (legal_transpose h))

theorem attains {a b : ℕ} {g : Board} (rows : ∀ i<side a, count (side b) (g i)=b)
    (cols : ∀ j<side b, count (side a) (transpose g j)=a) : clues (side a) (side b) g=target a b := by
  unfold clues rowScore target
  rw [sum_congr rfl (fun i hi => rows i (mem_range.mp hi)),sum_congr rfl (fun j hj => cols j (mem_range.mp hj))]
  simp

end FerlandBounds
