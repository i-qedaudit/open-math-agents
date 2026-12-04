import SixColumnShape
import SixCrossings

/-! Two neighboring columns with black marks in opposite halves lose at most one central white cell. -/
namespace SixPairs
open WeakLines RectLines SixColumnShape

def dark (color : Bool) : ℕ := if color then 0 else 1

theorem central_pair {a b : Line} (ha : Minimum 3 6 a) (hb : Minimum 3 6 b)
    (cross : ∃ i<6, a i=true ∧ b i=true) {u v : ℕ} (top : u<3) (bot : 3 ≤ v) (inside : v<6)
    (topMark : a u=false ∨ b u=false) (botMark : a v=false ∨ b v=false) :
    dark (a 2)+dark (a 3)+dark (b 2)+dark (b 3) ≤ 1 := by
  obtain ⟨i,ir,aw,bw⟩ := cross
  have aliveA : ∃ j<6, a j=true := ⟨i,ir,aw⟩
  have aliveB : ∃ j<6, b j=true := ⟨i,ir,bw⟩
  have sameA (x : a 2=false) : a 3=true := bottom_triple ha aliveA x (by decide)
  have sameB (x : b 2=false) : b 3=true := bottom_triple hb aliveB x (by decide)
  have same2 (x : a 2=false) (y : b 2=false) : False := by
    have vA := bottom_triple ha aliveA x inside
    have vB := bottom_triple hb aliveB y inside
    simp [bot] at vA vB
    rcases botMark with h|h <;> simp_all
  have same3 (x : a 3=false) (y : b 3=false) : False := by
    have vA := top_triple ha aliveA x (i:=u) (by omega)
    have vB := top_triple hb aliveB y (i:=u) (by omega)
    simp [top] at vA vB
    rcases topMark with h|h <;> simp_all
  have opposed (x : a 2=false) (y : b 3=false) : False := by
    have ia := bottom_triple ha aliveA x ir
    have ib := top_triple hb aliveB y ir
    rw [aw] at ia
    rw [bw] at ib
    by_cases h : i<3
    · simp [show ¬3 ≤ i by omega] at ia
    · simp [h] at ib
  have opposed' (x : a 3=false) (y : b 2=false) : False := by
    have ia := top_triple ha aliveA x ir
    have ib := bottom_triple hb aliveB y ir
    rw [aw] at ia
    rw [bw] at ib
    by_cases h : i<3
    · simp [show ¬3 ≤ i by omega] at ib
    · simp [h] at ia
  cases a2 : a 2 <;> cases a3 : a 3 <;> cases b2 : b 2 <;> cases b3 : b 3 <;> simp_all [dark]

end SixPairs
