import SixTotals
import SixCrossings

/-! When a row of width 4b+3 is saturated, its separator columns force both middle rows white. -/
namespace SixTight
open FerlandBounds SixTotals SixCrossings SixColumnShape RectLines
open WeakGrid (Board transpose)
open WeakLines (count)

theorem tight_color {b j : ℕ} {w : WeakLines.Line} (ok : Minimum 3 (4*b+3) w)
    (sat : count (4*b+3) w=b+1) (hj : j<4*b+3) : w j=decide (j%4 ≠ 3) :=
  maximal_color (k:=3) (t:=b) hj ok sat

theorem separator_live {b u j : ℕ} {g : Board} (ok : Rules 6 (4*b+3) g) (ur : u<6)
    (sat : count (4*b+3) (g u)=b+1) (hj : j<4*b+3) (sep : j%4=3) :
    ∃ i<6, g i j=true := by
  have white (c : ℕ) (hc : c<4*b+3) (notSep : c%4 ≠ 3) : g u c=true := by
    rw [tight_color (ok.three.1 u ur) sat hc,decide_eq_true notSep]
  have left : cell 6 (4*b+3) g (u,j-1) := ⟨ur,by dsimp; omega,white _ (by omega) (by omega)⟩
  have right : cell 6 (4*b+3) g (u,j+1) := ⟨ur,by dsimp; omega,white _ (by omega) (by omega)⟩
  obtain ⟨i,ir,c,_⟩ := board_crosses (k:=j) ok left right (by omega) (by omega)
  exact ⟨i,ir,c⟩

theorem central_white {b u j : ℕ} {g : Board} (ok : Rules 6 (4*b+3) g) (small : u<3)
    (sat : count (4*b+3) (g u)=b+1) (hj : j<4*b+3) : g 2 j=true ∧ g 3 j=true := by
  have other : count (4*b+3) (g (5-u))=b+1 := (SixReversal.paired ok (by omega)).trans sat
  have a := tight_color (ok.three.1 u (by omega)) sat hj
  have c := tight_color (ok.three.1 (5-u) (by omega)) other hj
  by_cases sep : j%4=3
  · have alive := separator_live ok (by omega) sat hj sep
    simp only [sep,ne_self_iff_false,decide_false] at a c
    constructor
    · by_contra! bad
      have miss : g 2 j=false := by simpa using bad
      have forced := bottom_triple (w:=transpose g j) (ok.three.2 j hj) alive miss (i:=5-u) (by omega)
      simp [transpose,c,show 3 ≤ 5-u by omega] at forced
    · by_contra! bad
      have miss : g 3 j=false := by simpa using bad
      have forced := top_triple (w:=transpose g j) (ok.three.2 j hj) alive miss (i:=u) (by omega)
      simp [transpose,a,small] at forced
  · exact away ok small hj (a.trans (decide_eq_true sep)) (c.trans (decide_eq_true sep))

theorem inner_not_sat {b : ℕ} {g : Board} (ok : Rules 6 (4*b+3) g) (hb : 1 ≤ b) :
    count (4*b+3) (g 1) ≠ b+1 := by
  intro sat
  have other : count (4*b+3) (g 4)=b+1 := (SixReversal.paired ok (i:=1) (by decide)).trans sat
  have a : g 1 3=false := tight_color (ok.three.1 1 (by decide)) sat (by omega)
  have c : g 4 3=false := tight_color (ok.three.1 4 (by decide)) other (by omega)
  obtain ⟨i,ir,w⟩ := separator_live (j:=3) ok (by decide : 1<6) sat (by omega) (by decide)
  obtain ⟨s,hs,_,_⟩ := covering (w:=transpose g 3) ir w
  have minCol := ok.three.2 3 (by omega)
  obtain ⟨fit,interval⟩ := minCol s hs
  by_cases early : s ≤ 1
  · have q := interval 1 early (by omega)
    simp [transpose,a] at q
  · have q := interval 4 (by omega) (by omega)
    simp [transpose,c] at q

theorem tight_upper {b : ℕ} {g : Board} (ok : Rules 6 (4*b+3) g) (hb : 1 ≤ b) :
    RectGrid.clues 6 (4*b+3) g ≤ 4*b+3+max (6*b) (4*b+4) := by
  unfold RectGrid.clues
  rw [rows ok]
  have d := down ok
  have c0 := row_cap ok (i:=0) (by decide)
  have c1 := row_cap ok (i:=1) (by decide)
  have c2 := row_cap ok (i:=2) (by decide)
  by_cases any : ∃ u<3, count (4*b+3) (g u)=b+1
  · obtain ⟨u,ur,sat⟩ := any
    have mid := white_line (w:=g 2) (n:=4*b+3) (by omega) (fun j hj => (central_white ok ur sat hj).1)
    have notFull := inner_not_sat ok hb
    omega
  · push Not at any
    have a := any 0 (by decide)
    have e := any 1 (by decide)
    have f := any 2 (by decide)
    omega

end SixTight
