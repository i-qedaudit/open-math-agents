import SixInterior
import SixTight

/-! Universal bounds for all widths of a six-row crossword grid. -/
namespace SixUpper
open FerlandBounds SixTotals SixInterior SixTight RectGrid
open WeakGrid (Board)
open WeakLines (count)

def bonus (n : ℕ) : ℕ :=
  if n=3 ∨ n=4 then 6 else if n=8 ∨ n=12 then 4 else if n=7 ∨ n=16 ∨ n=20 then 2 else 0

def answer (n : ℕ) : ℕ := n+6*((n-1)/4)+bonus n

theorem four_upper {b : ℕ} {g : Board} (ok : Rules 6 (4*b) g) (hb : 1 ≤ b) :
    clues 6 (4*b) g+min 6 (2*(b/2)) ≤ 4*b+6*b := by
  unfold clues
  rw [rows ok]
  have d := down ok
  have c0 := row_cap ok (i:=0) (by decide)
  have c1 := row_cap ok (i:=1) (by decide)
  have c2 := row_cap ok (i:=2) (by decide)
  by_cases any : ∃ u<3, count (4*b) (g u)=b
  · obtain ⟨u,ur,sat⟩ := any
    have mid := central_runs ok hb ur sat
    rw [show count (4*b) (g 3)=count (4*b) (g 2) from SixReversal.paired ok (i:=2) (by decide)] at mid
    omega
  · push Not at any
    have a := any 0 (by decide)
    have e := any 1 (by decide)
    have f := any 2 (by decide)
    omega

theorem upper {n : ℕ} {g : Board} (hn : 3 ≤ n) (ok : Rules 6 n g) : clues 6 n g ≤ answer n := by
  by_cases r0 : n%4=0
  · obtain ⟨b,rfl⟩ : ∃ b, n=4*b := ⟨n/4,by omega⟩
    have h := four_upper ok (by omega)
    unfold answer bonus
    split_ifs <;> omega
  by_cases r3 : n%4=3
  · obtain ⟨b,rfl⟩ : ∃ b, n=4*b+3 := ⟨n/4,by omega⟩
    by_cases zero : b=0
    · subst b; exact plain_upper ok
    have h := tight_upper ok (by omega)
    unfold answer bonus
    split_ifs <;> omega
  · have h := plain_upper ok
    unfold answer bonus
    split_ifs <;> omega

end SixUpper
