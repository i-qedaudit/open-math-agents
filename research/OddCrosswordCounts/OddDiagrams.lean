import OddGridLines

/-! Ferrers diagrams with both coordinates increasing away from the central axes. -/
namespace OddDiagrams

structure Shape (a b : ℕ) where
  filled : ℕ → ℕ → Prop
  bounds : ∀ {i j}, filled i j → i < a ∧ j < b
  lower : ∀ {i j x y}, x ≤ i → y ≤ j → filled i j → filled x y

@[ext] theorem ext {a b : ℕ} {p q : Shape a b}
    (h : ∀ i j, p.filled i j ↔ q.filled i j) : p=q := by
  cases p
  cases q
  congr
  funext i j
  exact propext (h i j)

noncomputable instance {a b : ℕ} : Finite (Shape a b) := by
  classical
  let encode (d : Shape a b) (i : Fin a) (j : Fin b) : Bool := decide (d.filled i j)
  apply Finite.of_injective encode
  intro p q same
  apply ext
  intro i j
  by_cases hi : i < a
  · by_cases hj : j < b
    · have e := congrFun (congrFun same (⟨i,hi⟩ : Fin a)) (⟨j,hj⟩ : Fin b)
      simpa [encode] using e
    · exact iff_of_false (fun h => hj (p.bounds h).2) (fun h => hj (q.bounds h).2)
  · exact iff_of_false (fun h => hi (p.bounds h).1) (fun h => hi (q.bounds h).1)

noncomputable instance {a b : ℕ} : Fintype (Shape a b) := Fintype.ofFinite _

def flip {a b : ℕ} (d : Shape a b) : Shape b a where
  filled i j := d.filled j i
  bounds h := (d.bounds h).symm
  lower xi yj h := d.lower yj xi h

def full (a b : ℕ) : Shape a b where
  filled i j := i < a ∧ j < b
  bounds := id
  lower := by intros; exact ⟨by omega, by omega⟩

def blank (a b : ℕ) : Shape a b where
  filled _ _ := False
  bounds := False.elim
  lower _ _ h := h

/-- Crop a rectangle with its near corner at (u,v). -/
def crop {a b : ℕ} (d : Shape a b) (u v c e : ℕ) : Shape c e where
  filled i j := i < c ∧ j < e ∧ d.filled (u+i) (v+j)
  bounds h := ⟨h.1,h.2.1⟩
  lower := by
    intro i j x y xi yj h
    exact ⟨by omega,by omega,d.lower (by omega) (by omega) h.2.2⟩

/-- Insert u full near rows and v full near columns, then complete the rectangle with empty cells. -/
def frame (a b u v : ℕ) {c e : ℕ} (d : Shape c e) : Shape a b where
  filled i j := i < a ∧ j < b ∧ (i < u ∨ j < v ∨ d.filled (i-u) (j-v))
  bounds h := ⟨h.1,h.2.1⟩
  lower := by
    intro i j x y xi yj h
    refine ⟨by omega,by omega,?_⟩
    rcases h.2.2 with hi | hj | core
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (d.lower (by omega) (by omega) core))

theorem crop_frame {a b u v c e : ℕ} (d : Shape c e) (ac : u+c ≤ a) (be : v+e ≤ b) :
    crop (frame a b u v d) u v c e = d := by
  apply ext
  intro i j
  change (i < c ∧ j < e ∧ u+i < a ∧ v+j < b ∧
    (u+i < u ∨ v+j < v ∨ d.filled (u+i-u) (v+j-v))) ↔ d.filled i j
  simp only [Nat.add_sub_cancel_left]
  constructor
  · intro h
    rcases h.2.2.2.2 with lab | lab | v
    · omega
    · omega
    · exact v
  · intro h
    have bounds := d.bounds h
    exact ⟨by omega,by omega,by omega,by omega,Or.inr (Or.inr h)⟩

noncomputable def width {a b : ℕ} (d : Shape a b) (i : ℕ) : ℕ :=
  OddGridLines.peak b (fun k => d.filled i (k-1))

noncomputable def height {a b : ℕ} (d : Shape a b) (j : ℕ) : ℕ := width (flip d) j

theorem width_le {a b : ℕ} (d : Shape a b) (i : ℕ) : width d i ≤ b :=
  OddGridLines.peak_le _ _

theorem height_le {a b : ℕ} (d : Shape a b) (j : ℕ) : height d j ≤ a :=
  width_le (flip d) j

theorem mem_width {a b : ℕ} (d : Shape a b) (i j : ℕ) : d.filled i j ↔ j < width d i := by
  have down : ∀ x y, 0 < x → x ≤ y → d.filled i (y-1) → d.filled i (x-1) := by
    intro x y _ xy h
    exact d.lower le_rfl (by omega) h
  have h := OddGridLines.peak_spec (m:=b) down (i:=j+1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  constructor
  · intro yes
    exact h.mp ⟨(d.bounds yes).2,yes⟩
  · intro lt
    exact (h.mpr lt).2

theorem mem_height {a b : ℕ} (d : Shape a b) (i j : ℕ) : d.filled i j ↔ i < height d j :=
  mem_width (flip d) j i

noncomputable def split (a b : ℕ) :
    Shape (a+1) (b+1) ≃ Shape a (b+1) ⊕ Shape (a+1) b := by
  classical
  refine {
    toFun := fun d => if d.filled 0 b then .inl (crop d 1 0 a (b+1)) else .inr (crop d 0 0 (a+1) b)
    invFun := fun s => s.elim (frame (a+1) (b+1) 1 0) (frame (a+1) (b+1) 0 0)
    left_inv := ?_
    right_inv := ?_ }
  · intro d
    dsimp only
    split_ifs with top
    · apply ext
      intro i j
      change (i < a+1 ∧ j < b+1 ∧ (i < 1 ∨ j < 0 ∨
        (i-1 < a ∧ j-0 < b+1 ∧ d.filled (1+(i-1)) (0+(j-0))))) ↔ d.filled i j
      constructor
      · rintro ⟨hi,hj,zero|impossible|core⟩
        · exact d.lower (by omega) (by omega) top
        · omega
        · by_cases z : i=0
          · exact d.lower (by omega) (by omega) top
          · simpa [show 1+(i-1)=i by omega] using core.2.2
      · intro h
        have bounds := d.bounds h
        refine ⟨bounds.1,bounds.2,?_⟩
        by_cases z : i=0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨by omega,by omega,by simpa [show 1+(i-1)=i by omega] using h⟩)
    · apply ext
      intro i j
      change (i < a+1 ∧ j < b+1 ∧ (i < 0 ∨ j < 0 ∨
        (i-0 < a+1 ∧ j-0 < b ∧ d.filled (0+(i-0)) (0+(j-0))))) ↔ d.filled i j
      simp only [Nat.not_lt_zero, false_or,Nat.sub_zero,zero_add]
      constructor
      · exact fun h => h.2.2.2.2
      · intro h
        have bounds := d.bounds h
        have jb : j < b := by
          by_contra! ge
          exact top (d.lower (by omega) ge h)
        exact ⟨bounds.1,bounds.2,bounds.1,jb,h⟩
  · rintro (d|d)
    · dsimp only [Sum.elim_inl]
      have top : (frame (a+1) (b+1) 1 0 d).filled 0 b := ⟨by omega,by omega,Or.inl (by omega)⟩
      rw [if_pos top]
      exact
        congrArg (Sum.inl (β:=Shape (a+1) b)) (crop_frame d (by omega : 1+a ≤ a+1) (by omega : 0+(b+1) ≤ b+1))
    · dsimp only [Sum.elim_inr]
      have top : ¬(frame (a+1) (b+1) 0 0 d).filled 0 b := by
        rintro ⟨_,_,h|h|h⟩
        · omega
        · omega
        · have edge := d.bounds h
          omega
      rw [if_neg top]
      exact
        congrArg (Sum.inr (α:=Shape a (b+1))) (crop_frame d (by omega : 0+(a+1) ≤ a+1) (by omega : 0+b ≤ b+1))

theorem card (a b : ℕ) : Fintype.card (Shape a b) = (a+b).choose a := by
  induction a generalizing b with
  | zero =>
    have one : Unique (Shape 0 b) := {
      default := blank 0 b
      uniq := fun d => ext fun i j => iff_of_false (fun h => (Nat.not_lt_zero i) (d.bounds h).1) id }
    simp
  | succ a ih =>
    induction b with
    | zero =>
      have one : Unique (Shape (a+1) 0) := {
        default := blank (a+1) 0
        uniq := fun d => ext fun i j => iff_of_false (fun h => (Nat.not_lt_zero j) (d.bounds h).2) id }
      simp
    | succ b prev =>
      rw [Fintype.card_congr (split a b),Fintype.card_sum,ih,prev]
      rw [show a+1+b=a+(b+1) by omega, show a+1+(b+1)=a+(b+1)+1 by omega,
        Nat.choose_succ_succ]

end OddDiagrams
