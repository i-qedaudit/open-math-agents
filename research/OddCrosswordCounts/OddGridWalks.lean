import OddGridEncoding

/-! Connectivity of arbitrary encoded boards. A quadrant connects its two adjacent arms
at the square with distance one from each axis. -/
namespace OddGridWalks
open OddDiagrams OddGridGeometry OddGridEncoding

theorem adj_sym {p q : Point} (h : adjacent p q) : adjacent q p := by
  unfold adjacent at *
  omega

theorem join {g : Board} {p q s : Point} (a : Walk g p q) (b : Walk g q s) : Walk g p s := by
  induction b with
  | start _ => exact a
  | step _ edge white ih => exact .step ih edge white

theorem end_white {g : Board} {p q : Point} (w : Walk g p q) : g q.1 q.2 := by
  cases w <;> assumption

theorem rev {g : Board} {p q : Point} (w : Walk g p q) : Walk g q p := by
  induction w with
  | start hp => exact .start _ hp
  | @step q r prev edge hr ih =>
    exact join (.step (.start r hr) (adj_sym edge) (end_white prev)) ih

theorem neighbor (s : Bool) (i : ℕ) :
    loc s i+1=loc s (i+1) ∨ loc s (i+1)+1=loc s i := by
  cases s <;> simp [loc]

theorem unit (s : Bool) : loc s 0=1 ∨ loc s 0+1=0 := by cases s <;> decide

theorem along_row {m : ℕ} (d : Data m) (s : Bool) (i : ℕ) (hi : i < d.vertical.val) :
    Walk d.board (loc s 0,0) (loc s i,0) := by
  induction i with
  | zero => exact .start _ ((at_row_axis d s 0).mpr hi)
  | succ i ih =>
    exact .step (ih (by omega)) (Or.inr ⟨rfl,neighbor s i⟩) ((at_row_axis d s _).mpr hi)

theorem along_col {m : ℕ} (d : Data m) (s : Bool) (j : ℕ) (hj : j < d.horizontal.val) :
    Walk d.board (0,loc s 0) (0,loc s j) := by
  induction j with
  | zero => exact .start _ ((at_col_axis d s 0).mpr hj)
  | succ j ih =>
    exact .step (ih (by omega)) (Or.inl ⟨rfl,neighbor s j⟩) ((at_col_axis d s _).mpr hj)

theorem inside_quadrant {m : ℕ} (d : Data m) (sr sc : Bool) (i j : ℕ)
    (white : (d.quad sr sc).filled i j) :
    Walk d.board (loc sr 0,loc sc 0) (loc sr i,loc sc j) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact .start _ ((at_corner ..).mpr white)
    | succ j ih =>
      have prev := (d.quad sr sc).lower (x:=0) (y:=j) le_rfl (by omega) white
      exact .step (ih prev) (Or.inl ⟨rfl,neighbor sc j⟩) ((at_corner ..).mpr white)
  | succ i ih =>
    have prev := (d.quad sr sc).lower (x:=i) (y:=j) (by omega) le_rfl white
    exact .step (ih j prev) (Or.inr ⟨rfl,neighbor sr i⟩) ((at_corner ..).mpr white)

theorem near_white {m : ℕ} {d : Shape m m} : d ≠ blank m m ↔ d.filled 0 0 := by
  constructor
  · contrapose!
    intro no
    apply OddDiagrams.ext
    intro i j
    exact iff_of_false (fun w => no (d.lower (by omega) (by omega) w)) id
  · intro w e
    rw [e] at w
    exact w

def Connected {m : ℕ} (d : Data m) : Prop :=
  ∀ p q : Point, d.board p.1 p.2 → d.board q.1 q.2 → Walk d.board p q

theorem links {m : ℕ} (d : Data m) (vr : 0 < d.vertical.val) (hc : 0 < d.horizontal.val)
    (link : d.center=true ∨ (d.nw ≠ blank m m ∧ d.ne ≠ blank m m)) : Connected d := by
  let anchor : Point := (loc false 0,0)
  have row0 (s : Bool) := (at_row_axis d s 0).mpr vr
  have col0 (s : Bool) := (at_col_axis d s 0).mpr hc
  have cross (sr sc : Bool) : Walk d.board (loc sr 0,0) (0,loc sc 0) := by
    have vx := unit sr
    have vy := unit sc
    rcases link with h|h
    · have first : Walk d.board (loc sr 0,0) (0,0) := .step (.start _ (row0 sr))
        (Or.inr ⟨rfl,by change loc sr 0+1=0 ∨ 0+1=loc sr 0; omega⟩) ((at_center d).mpr h)
      exact .step first (Or.inl ⟨rfl,by change 0+1=loc sc 0 ∨ loc sc 0+1=0; omega⟩) (col0 sc)
    · have quad : (d.quad sr sc).filled 0 0 := by
        unfold Data.quad
        split <;> exact (near_white.mp (by first | exact h.1 | exact h.2))
      have first : Walk d.board (loc sr 0,0) (loc sr 0,loc sc 0) := .step (.start _ (row0 sr))
        (Or.inl ⟨rfl,by change 0+1=loc sc 0 ∨ loc sc 0+1=0; omega⟩) ((at_corner ..).mpr quad)
      exact .step first (Or.inr ⟨rfl,by change loc sr 0+1=0 ∨ 0+1=loc sr 0; omega⟩) (col0 sc)
  have firstRow (s : Bool) : Walk d.board anchor (loc s 0,0) := join (cross false false) (rev (cross s false))
  have all (x y : ℤ) : d.board x y → Walk d.board anchor (x,y) := by
    apply coordinates (p:=fun a => ∀ b, d.board a b → Walk d.board anchor (a,b)) (x:=x) _ _ y
    · apply coordinates
      · intro w
        exact .step (.start _ (row0 false)) (by norm_num [adjacent,loc] : adjacent (loc false 0,0) (0,0)) w
      · intro sc j w
        exact join (cross false sc) (along_col d sc j ((at_col_axis ..).mp w))
    · intro sr i
      apply coordinates
      · intro w
        exact join (firstRow sr) (along_row d sr i ((at_row_axis ..).mp w))
      · intro sc j w
        have yes := (at_corner ..).mp w
        have near := (d.quad sr sc).lower (x:=0) (y:=0) (by omega) (by omega) yes
        have vy := unit sc
        have hop : Walk d.board anchor (loc sr 0,loc sc 0) := .step (firstRow sr)
          (Or.inl ⟨rfl,by change 0+1=loc sc 0 ∨ loc sc 0+1=0; omega⟩) ((at_corner ..).mpr near)
        exact join hop (inside_quadrant d sr sc i j yes)
  intro p q wp wq
  exact join (rev (all p.1 p.2 wp)) (all q.1 q.2 wq)

def lateral (q : Bool) (y : ℤ) := if q then y else -y

theorem cones {m : ℕ} (d : Data m) (q : Bool) (dark : d.center=false)
    (missing : (if q then d.nw else d.ne)=blank m m) {p : Point} (w : d.board p.1 p.2) :
    ((p.1 ≤ 0 ∧ 0 ≤ lateral q p.2) ∨ (0 ≤ p.1 ∧ lateral q p.2 ≤ 0)) ∧
      (p.1 ≠ 0 ∨ lateral q p.2 ≠ 0) := by
  have nonzero : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! z
    rw [z.1,z.2,at_center,dark] at w
    contradiction
  constructor
  · by_contra! outside
    cases q
    · simp only [lateral,Bool.false_eq_true,if_false] at outside missing
      have xi : p.1 ≠ 0 := by omega
      have yj : p.2 ≠ 0 := by omega
      have diff : decide (0 < p.1) ≠ decide (0 < p.2) := by
        by_cases h : 0 < p.1
        · simp [h,show ¬0 < p.2 by omega]
        · simp [h,show 0 < p.2 by omega]
      simp [Data.board,xi,yj,Data.quad,diff,missing,blank] at w
    · simp only [lateral,if_true] at outside missing
      have xi : p.1 ≠ 0 := by omega
      have yj : p.2 ≠ 0 := by omega
      have same : decide (0 < p.1) = decide (0 < p.2) := by
        by_cases h : 0 < p.1
        · simp [h,show 0 < p.2 by omega]
        · simp [h,show ¬0 < p.2 by omega]
      simp [Data.board,xi,yj,Data.quad,same,missing,blank] at w
  · cases q <;> simp [lateral] <;> omega

theorem separated {m : ℕ} (d : Data m) (q : Bool) (dark : d.center=false)
    (missing : (if q then d.nw else d.ne)=blank m m) {p t : Point} (w : Walk d.board p t)
    (origin : p.1 ≤ 0 ∧ 0 ≤ lateral q p.2) : t.1 ≤ 0 ∧ 0 ≤ lateral q t.2 := by
  induction w with
  | start _ => exact origin
  | @step a b prev edge wb ih =>
    have ca := cones d q dark missing (p:=a) (end_white prev)
    have cb := cones d q dark missing (p:=b) wb
    rcases edge with ⟨_,x|x⟩|⟨_,x|x⟩ <;> cases q <;> simp only [lateral, Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem black_needs_quadrants {m : ℕ} (d : Data m) (dark : d.center=false) (v : 0 < d.vertical.val)
    (conn : Connected d) : d.nw ≠ blank m m ∧ d.ne ≠ blank m m := by
  have north := (at_row_axis d false 0).mpr v
  have south := (at_row_axis d true 0).mpr v
  have w := conn (loc false 0,0) (loc true 0,0) north south
  have no (q : Bool) (missing : (if q then d.nw else d.ne)=blank m m) : False := by
    have last := separated d q dark missing w (by cases q <;> decide)
    have impossible := last.1
    norm_num [loc] at impossible
  exact ⟨no true,no false⟩

end OddGridWalks
