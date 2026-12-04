import RigidityProjection

/-! A path from a corner to its half-turn partner must cross the boundary of each corner region. -/
namespace RigidityCorners
open FerlandBounds FerlandWalks BlackBands RigidityProjection
open WeakGrid (Board)

def column (w : ℕ) (flip : Bool) (j : ℕ) := if flip then w-1-j else j
def region (large : Bool) (i j : ℕ) : Prop :=
  if large then i<5 ∧ j<5 ∧ i+j ≤ 6 else i<3 ∧ j<3

def rim (large : Bool) (i j : ℕ) : Prop :=
  if large then (i<3 ∧ j=5) ∨ (j<3 ∧ i=5) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=3)
  else (i<3 ∧ j=3) ∨ (j<3 ∧ i=3)

def Clear (_h w : ℕ) (g : Board) : Prop := ∀ flip large : Bool,
  g 2 (column w flip 2)=true →
    ∃ i<6, ∃ j<6, rim large i j ∧ g i (column w flip j)=true

theorem column_bound {w j : ℕ} (hj : j<w) (flip : Bool) : column w flip j<w := by
  cases flip <;> simp [column]
  all_goals omega

theorem column_back {w j : ℕ} (hj : j<w) (flip : Bool) : column w flip (column w flip j)=j := by
  cases flip <;> simp [column]
  all_goals omega

theorem column_adj {w : ℕ} (flip : Bool) {a b : Point} (ha : a.2<w) (hb : b.2<w) (e : Adj a b) :
    Adj (a.1,column w flip a.2) (b.1,column w flip b.2) := by
  cases flip <;> dsimp [column,Adj] at * <;> omega

theorem boundary {a b : Point} {large : Bool} (aIn : region large a.1 a.2)
    (edge : Adj a b) (bOut : ¬region large b.1 b.2) : rim large b.1 b.2 := by
  cases large <;> dsimp [region,rim,Adj] at * <;> omega

theorem rim_bound {large : Bool} {i j : ℕ} (atRim : rim large i j) : i<6 ∧ j<6 := by
  cases large <;> dsimp [rim] at * <;> omega

theorem clear_of_rules {h w : ℕ} {g : Board} (hn : 10 ≤ h) (wn : 10 ≤ w) (rules : Rules h w g) :
    Clear h w g := by
  intro flip large white
  by_contra blocked
  let j := column w flip 2
  have jb : j<w := column_bound (by omega) flip
  let anchor : Point := (2,j)
  let opposite : Point := (h-1-2,w-1-j)
  have live : cell h w g anchor := ⟨by dsimp [anchor]; omega,jb,white⟩
  have other : cell h w g opposite :=
    ⟨by dsimp [opposite]; omega,by dsimp [opposite]; omega,(rules.turn 2 (by omega) j jb).trans white⟩
  let zone (p : Point) := region large p.1 (column w flip p.2)
  have start : zone anchor := by
    change region large 2 (column w flip (column w flip 2))
    rw [column_back (by omega)]
    cases large <;> unfold region <;> decide
  have closed {a b : Point} (wa : cell h w g a) (wb : cell h w g b) (edge : Adj a b) (within : zone a) :
      zone b := by
    by_contra outside
    have atRim := boundary within (column_adj flip wa.2.1 wb.2.1 edge) outside
    obtain ⟨ib,jb'⟩ := rim_bound atRim
    apply blocked
    refine ⟨b.1,ib,column w flip b.2,jb',atRim,?_⟩
    rw [column_back wb.2.1]
    exact wb.2.2
  have stays {a b : Point} (path : Walk (cell h w g) a b) (aIn : zone a) : zone b := by
    induction path with
    | start => exact aIn
    | step prev edge wb ih => exact closed prev.finish wb edge ih
  have atEnd := stays (rules.connected _ _ live other) start
  change region large (h-1-2) _ at atEnd
  cases large <;> dsimp [region] at atEnd <;> omega

theorem dim_ten {s : ℕ} (hs : 1 ≤ s) : 10 ≤ dim (kept s) := by unfold dim kept; omega

theorem embed_corner {s j : ℕ} (hs : 1 ≤ s) (hj : j<6) (flip : Bool) :
    embed s (column (dim (kept s)) flip j)=column (dim s) flip j := by
  have bound := dim_ten hs
  cases flip with
  | false => simp [column,embed,show j<7 by omega]
  | true =>
    simp only [column,if_true]
    rw [embed_mirror (by omega)]
    simp [embed,show j<7 by omega]

theorem clear_projected {r s : ℕ} {g : Board} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (rules : Rules (dim r) (dim s) g) :
    Clear (dim (kept r)) (dim (kept s)) (restrictBoard r s g) := by
  intro flip large white
  change g (embed r 2) (embed s (column (dim (kept s)) flip 2))=true at white
  rw [embed_corner hs (by decide)] at white
  change g 2 _=true at white
  have original := clear_of_rules (by unfold dim; omega) (by unfold dim; omega) rules
  obtain ⟨i,hi,j,hj,atRim,live⟩ := original flip large white
  refine ⟨i,hi,j,hj,atRim,?_⟩
  change g (embed r i) (embed s (column (dim (kept s)) flip j))=true
  rw [embed_corner hs hj]
  simpa only [embed,if_pos (show i<7 by omega)] using live

end RigidityCorners
