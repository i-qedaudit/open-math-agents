import OddDiagrams

/-! The original finite square has integer coordinates from -m to m. A white cell
belongs to a white interval in each direction, and the four board edges are occupied. -/
namespace OddGridGeometry
open OddGridLines OddDiagrams

abbrev Board := ℤ → ℤ → Prop
abbrev Point := ℤ × ℤ

def adjacent (p q : Point) : Prop :=
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

inductive Walk (g : Board) : Point → Point → Prop where
  | start (p) (hp : g p.1 p.2) : Walk g p p
  | step {p q r} (prev : Walk g p q) (edge : adjacent q r) (white : g r.1 r.2) : Walk g p r

structure Rules (m : ℕ) (g : Board) : Prop where
  bounds : ∀ {i j}, g i j → -(m:ℤ) ≤ i ∧ i ≤ m ∧ -(m:ℤ) ≤ j ∧ j ≤ m
  rows : ∀ i, longRuns m (g i)
  cols : ∀ j, longRuns m (fun i => g i j)
  turn : ∀ i j, g (-i) (-j) ↔ g i j
  top : ∃ j, g (-(m:ℤ)) j
  bottom : ∃ j, g m j
  left : ∃ i, g i (-(m:ℤ))
  right : ∃ i, g i m
  connected : ∀ p q : Point, g p.1 p.2 → g q.1 q.2 → Walk g p q

theorem crosses {g : Board} {p q : Point} (w : Walk g p q) (coord : Point → ℤ)
    (unit : ∀ a b, adjacent a b → coord b ≤ coord a+1) :
    ∀ z, coord p ≤ z → z ≤ coord q → ∃ x : Point, g x.1 x.2 ∧ coord x=z := by
  induction w with
  | start hp => intro z lb ub; exact ⟨_,hp,by omega⟩
  | @step q r w edge hr ih =>
    intro z lb ub
    by_cases done : z ≤ coord q
    · exact ih z lb done
    · have close := unit q r edge
      exact ⟨r,hr,by omega⟩

theorem row_nonempty {m : ℕ} {g : Board} (r : Rules m g) {i : ℤ}
    (lo : -(m:ℤ) ≤ i) (hi : i ≤ m) : ∃ j, g i j := by
  obtain ⟨a,ta⟩ := r.top
  obtain ⟨b,bb⟩ := r.bottom
  have w := r.connected (-(m:ℤ),a) (m,b) ta bb
  have unit : ∀ a b : Point, adjacent a b → b.1 ≤ a.1+1 := by
    intro a b e
    rcases e with ⟨_,_⟩ | ⟨_,h|h⟩ <;> omega
  obtain ⟨p,white,e⟩ := crosses w Prod.fst unit i lo hi
  exact ⟨p.2,e ▸ white⟩

theorem col_nonempty {m : ℕ} {g : Board} (r : Rules m g) {j : ℤ}
    (lo : -(m:ℤ) ≤ j) (hi : j ≤ m) : ∃ i, g i j := by
  obtain ⟨a,ta⟩ := r.left
  obtain ⟨b,bb⟩ := r.right
  have w := r.connected (a,-(m:ℤ)) (b,m) ta bb
  have unit : ∀ a b : Point, adjacent a b → b.2 ≤ a.2+1 := by
    intro a b e
    rcases e with ⟨_,h|h⟩ | ⟨_,_⟩ <;> omega
  obtain ⟨p,white,e⟩ := crosses w Prod.snd unit j lo hi
  exact ⟨p.1,e ▸ white⟩

theorem row_bounded {m : ℕ} {g : Board} (r : Rules m g) (i : ℤ) : bounded m (g i) :=
  fun _ h => (r.bounds h).2.2

theorem col_bounded {m : ℕ} {g : Board} (r : Rules m g) (j : ℤ) :
    bounded m (fun i => g i j) := fun _ h => ⟨(r.bounds h).1,(r.bounds h).2.1⟩

/-- Coordinate on one side of the central axis, with distances numbered starting at zero. -/
def loc (positive : Bool) (i : ℕ) : ℤ := if positive then (i:ℤ)+1 else -((i:ℤ)+1)

theorem loc_neg (s : Bool) (i : ℕ) : loc (!s) i = -loc s i := by cases s <;> simp [loc]

theorem nearer (s : Bool) {x i : ℕ} (h : x ≤ i) :
    (0 < loc s x ∧ loc s x ≤ loc s i) ∨ (loc s i ≤ loc s x ∧ loc s x < 0) := by
  cases s <;> simp [loc] <;> omega

def quadrant {m : ℕ} {g : Board} (hm : 0 < m) (r : Rules m g) (sr sc : Bool) : Shape m m where
  filled i j := g (loc sr i) (loc sc j)
  bounds := by
    intro i j h
    have b := r.bounds h
    cases sr <;> cases sc <;> simp only [loc, Bool.false_eq_true, if_false, if_true] at b <;> omega
  lower := by
    intro i j x y xi yj h
    have top := towards_center hm (col_bounded r (loc sc j)) (r.cols _) h (nearer sr xi)
    exact towards_center hm (row_bounded r (loc sr x)) (r.rows _) top (nearer sc yj)

theorem opposite {m : ℕ} {g : Board} (hm : 0 < m) (r : Rules m g) (sr sc : Bool) :
    quadrant hm r (!sr) (!sc) = quadrant hm r sr sc := by
  apply OddDiagrams.ext
  intro i j
  change g (loc (!sr) i) (loc (!sc) j) ↔ g (loc sr i) (loc sc j)
  rw [loc_neg,loc_neg]
  exact r.turn _ _

theorem black_arms {m : ℕ} {w : Line} (hm : 0 < m) (inside : bounded m w)
    (long : longRuns m w) (symmetric : ∀ x, w (-x) ↔ w x)
    (nonempty : ∃ x, w x) (black : ¬w 0) {y : ℤ}
    (bound : -(m:ℤ) ≤ y ∧ y ≤ m) (hy : y ≠ 0) : w y := by
  obtain ⟨x,hx⟩ := nonempty
  have ne : x ≠ 0 := by rintro rfl; exact black hx
  by_cases sign : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)
  · apply black_half hm inside long black hx
    omega
  · apply black_half hm inside long black ((symmetric x).mpr hx)
    omega

theorem middle_arms {m : ℕ} {g : Board} (hm : 0 < m) (r : Rules m g)
    (black : ¬g 0 0) {y : ℤ} (lo : -(m:ℤ) ≤ y) (hi : y ≤ m) (ne : y ≠ 0) :
    g 0 y ∧ g y 0 := by
  constructor
  · apply black_arms hm (row_bounded r 0) (r.rows 0) _ (row_nonempty r (by omega) (by omega)) black ⟨lo,hi⟩ ne
    intro x
    simpa using r.turn 0 x
  · apply black_arms hm (col_bounded r 0) (r.cols 0) _ (col_nonempty r (by omega) (by omega)) black ⟨lo,hi⟩ ne
    intro x
    simpa using r.turn x 0

end OddGridGeometry
