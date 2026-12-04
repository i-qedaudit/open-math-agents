import OddGridWalks

/-! Translate the row and column rules on an actual grid to conditions on diagram widths. -/
namespace OddGridProfiles
open OddGridLines OddGridGeometry OddGridEncoding OddDiagrams OddGridWalks

def good (m : ℕ) (w : Line) : Prop := longRuns m w ∧ ∃ z, w z

def splitHalves (m a b : ℕ) : Prop :=
  (a=0 ∨ a=m) ∧ (b=0 ∨ b=m) ∧ (0 < a ∨ 0 < b)

def lineRule (m a b : ℕ) (h : Bool) : Prop := if h then m ≤ a+1+b else splitHalves m a b

theorem line_swap (m a b : ℕ) (h : Bool) : lineRule m a b h ↔ lineRule m b a h := by
  cases h <;> simp only [lineRule, splitHalves,Bool.false_eq_true,if_false,if_true] <;> omega

theorem segment_rule {m l r : ℕ} (hm : 0 < m) (hl : l ≤ m) (hr : r ≤ m) (h : Bool) :
    good m (OddGridLines.segment l r h) ↔ lineRule m l r h := by
  cases h with
  | false =>
    simp only [good,black_center_iff hm hl hr,lineRule, Bool.false_eq_true,if_false,splitHalves]
    have nonempty : (∃ z, OddGridLines.segment l r false z) ↔ 0 < l ∨ 0 < r := by
      constructor
      · rintro ⟨z,hz⟩
        simp only [OddGridLines.segment,Bool.false_eq_true,and_false,false_or] at hz
        omega
      · rintro (a|b)
        · exact ⟨-1,Or.inl (by constructor <;> omega)⟩
        · exact ⟨1,Or.inr (Or.inr (by constructor <;> omega))⟩
    rw [nonempty]
    tauto
  | true =>
    simp only [good,white_center_iff hm,lineRule,if_true]
    exact and_iff_left ⟨0,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩

theorem segment_middle (l r : ℕ) (h : Bool) : OddGridLines.segment l r h 0 ↔ h=true := by simp [OddGridLines.segment]

theorem segment_side (l r : ℕ) (h s : Bool) (i : ℕ) :
    OddGridLines.segment l r h (loc s i) ↔ i < (if s then r else l) := by
  cases s <;> simp [OddGridLines.segment,loc] <;> omega

theorem describe_row {m : ℕ} (d : Data m) (s : Bool) (i : ℕ) :
    d.board (loc s i) = OddGridLines.segment (width (d.quad s false) i) (width (d.quad s true) i)
      (decide (i < d.vertical.val)) := by
  funext y
  apply propext
  apply coordinates (p:=fun y => d.board (loc s i) y ↔ _) _ _ y
  · simp [at_row_axis,segment_middle]
  · intro t j
    rw [at_corner,segment_side]
    cases t <;> exact mem_width _ _ _

theorem describe_col {m : ℕ} (d : Data m) (s : Bool) (j : ℕ) :
    (fun x => d.board x (loc s j)) = OddGridLines.segment (height (d.quad false s) j) (height (d.quad true s) j)
      (decide (j < d.horizontal.val)) := by
  funext x
  apply propext
  apply coordinates (p:=fun x => d.board x (loc s j) ↔ _) _ _ x
  · simp [at_col_axis,segment_middle]
  · intro t i
    rw [at_corner,segment_side]
    cases t <;> exact mem_height _ _ _

theorem middle_row {m : ℕ} (d : Data m) :
    d.board 0 = OddGridLines.segment d.horizontal.val d.horizontal.val d.center := by
  funext x
  apply propext
  apply coordinates (p:=fun y => d.board 0 y ↔ OddGridLines.segment _ _ _ y) _ _ x
  · rw [at_center,segment_middle]
  · intro s i
    rw [at_col_axis,segment_side]
    simp

theorem middle_col {m : ℕ} (d : Data m) :
    (fun x => d.board x 0) = OddGridLines.segment d.vertical.val d.vertical.val d.center := by
  funext x
  apply propext
  apply coordinates (p:=fun y => d.board y 0 ↔ OddGridLines.segment _ _ _ y) _ _ x
  · rw [at_center,segment_middle]
  · intro s i
    rw [at_row_axis,segment_side]
    simp

def axis (m n : ℕ) (h : Bool) : Prop := if h then m ≤ 2*n+1 else n=m

theorem axis_rule {m n : ℕ} (hm : 0 < m) (small : n ≤ m) (h : Bool) :
    good m (OddGridLines.segment n n h) ↔ axis m n h := by
  rw [segment_rule hm small small]
  cases h <;> simp only [axis,lineRule,splitHalves,Bool.false_eq_true,if_false,if_true] <;> omega

def profile {m : ℕ} (a b : Shape m m) (reach : ℕ) : Prop :=
  ∀ i, i < m → lineRule m (width a i) (width b i) (decide (i < reach))

def Local {m : ℕ} (d : Data m) : Prop :=
  axis m d.vertical.val d.center ∧ axis m d.horizontal.val d.center ∧
  profile d.nw d.ne d.vertical.val ∧ profile (flip d.nw) (flip d.ne) d.horizontal.val ∧
  (d.center=true ∨ (d.nw ≠ blank m m ∧ d.ne ≠ blank m m))

theorem radial_row {m : ℕ} (hm : 0 < m) (d : Data m) (s : Bool) (i : ℕ) :
    good m (d.board (loc s i)) ↔ lineRule m (width d.nw i) (width d.ne i) (decide (i < d.vertical.val)) := by
  rw [describe_row,segment_rule hm (width_le ..) (width_le ..)]
  cases s
  · rfl
  · exact line_swap ..

theorem radial_col {m : ℕ} (hm : 0 < m) (d : Data m) (s : Bool) (j : ℕ) :
    good m (fun x => d.board x (loc s j)) ↔ lineRule m (width (flip d.nw) j)
      (width (flip d.ne) j) (decide (j < d.horizontal.val)) := by
  rw [describe_col,segment_rule hm (height_le ..) (height_le ..)]
  cases s
  · rfl
  · exact line_swap ..

theorem box {m : ℕ} (d : Data m) {i j : ℤ} (white : d.board i j) :
    -(m:ℤ) ≤ i ∧ i ≤ m ∧ -(m:ℤ) ≤ j ∧ j ≤ m := by
  have radius (z : ℤ) (inside : index z < m) : -(m:ℤ) ≤ z ∧ z ≤ m := by
    cases z <;> simp [index] at inside ⊢ <;> omega
  by_cases iz : i=0
  · subst i
    by_cases jz : j=0
    · subst j; omega
    · simp [Data.board,jz] at white
      have hj := d.horizontal.isLt
      have b := radius j (by omega)
      omega
  · by_cases jz : j=0
    · subst j
      simp [Data.board,iz] at white
      have hi := d.vertical.isLt
      have b := radius i (by omega)
      omega
    · simp only [Data.board,iz,jz,if_false] at white
      have dlim := (d.quad _ _).bounds white
      have ro := radius i dlim.1
      have co := radius j dlim.2
      omega

theorem rotate {m : ℕ} (d : Data m) (i j : ℤ) : d.board (-i) (-j) ↔ d.board i j := by
  apply coordinates (p:=fun x => ∀ y, d.board (-x) (-y) ↔ d.board x y) (x:=i) _ _ j
  · apply coordinates
    · simp
    · intro s i
      rw [neg_zero,←loc_neg,at_col_axis,at_col_axis]
  · intro s i
    apply coordinates
    · rw [neg_zero,←loc_neg,at_row_axis,at_row_axis]
    · intro t j
      rw [←loc_neg,←loc_neg,at_corner,at_corner]
      cases s <;> cases t <;> rfl

theorem good_rows {m : ℕ} (hm : 0 < m) (d : Data m) (center : axis m d.horizontal.val d.center)
    (pr : profile d.nw d.ne d.vertical.val) (x : ℤ) (lo : -(m:ℤ) ≤ x) (hi : x ≤ m) :
    good m (d.board x) := by
  by_cases z : x=0
  · subst x
    rw [middle_row,axis_rule hm (by omega : d.horizontal.val ≤ m)]
    exact center
  · rw [← loc_index z]
    apply (radial_row hm d _ _).mpr
    have small : index x < m := by cases x <;> simp_all [index] <;> omega
    exact pr _ small

theorem good_cols {m : ℕ} (hm : 0 < m) (d : Data m) (center : axis m d.vertical.val d.center)
    (pr : profile (flip d.nw) (flip d.ne) d.horizontal.val) (x : ℤ) (lo : -(m:ℤ) ≤ x) (hi : x ≤ m) :
    good m (fun y => d.board y x) := by
  by_cases z : x=0
  · subst x
    rw [middle_col,axis_rule hm (by omega : d.vertical.val ≤ m)]
    exact center
  · rw [← loc_index z]
    apply (radial_col hm d _ _).mpr
    have small : index x < m := by cases x <;> simp_all [index] <;> omega
    exact pr _ small

theorem rules_iff {m : ℕ} (hm : 2 ≤ m) (d : Data m) : Rules m d.board ↔ Local d := by
  have pos : 0 < m := by omega
  have valid (n : ℕ) (h : Bool) (a : axis m n h) : 0 < n := by cases h <;> simp [axis] at a <;> omega
  constructor
  · intro r
    have v : good m (fun i => d.board i 0) :=
      ⟨r.cols _,col_nonempty r (by omega : -(m:ℤ) ≤ 0) (by omega)⟩
    have h : good m (d.board 0) := ⟨r.rows _,row_nonempty r (by omega : -(m:ℤ) ≤ 0) (by omega)⟩
    rw [middle_row,axis_rule pos (by omega : d.horizontal.val ≤ m)] at h
    rw [middle_col,axis_rule pos (by omega : d.vertical.val ≤ m)] at v
    refine ⟨v,h,?_,?_,?_⟩
    · intro i im
      apply (radial_row pos d true i).mp
      exact ⟨r.rows _,row_nonempty r (by simp [loc]; omega) (by simp [loc]; omega)⟩
    · intro j jm
      apply (radial_col pos d true j).mp
      exact ⟨r.cols _,col_nonempty r (by simp [loc]; omega) (by simp [loc]; omega)⟩
    · cases dark : d.center with
      | true => exact Or.inl rfl
      | false => exact Or.inr (black_needs_quadrants d dark (valid _ _ v) r.connected)
  · rintro ⟨v,h,rows,cols,conn⟩
    exact {
      bounds := box d
      rows := fun i x yes => (good_rows pos d h rows i (box d yes).1 (box d yes).2.1).1 x yes
      cols := fun j x yes => (good_cols pos d v cols j (box d yes).2.2.1 (box d yes).2.2.2).1 x yes
      turn := rotate d
      top := (good_rows pos d h rows _ (by omega) (by omega)).2
      bottom := (good_rows pos d h rows _ (by omega) (by omega)).2
      left := (good_cols pos d v cols _ (by omega) (by omega)).2
      right := (good_cols pos d v cols _ (by omega) (by omega)).2
      connected := links d (valid _ _ v) (valid _ _ h) conn }

end OddGridProfiles
