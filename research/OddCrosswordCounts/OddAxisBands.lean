import OddBorders

/-! Classification of a Ferrers diagram whose outside rows or columns must be empty or full. -/
namespace OddAxisBands
open OddDiagrams OddBorders

def fits {m : ℕ} (d : Shape m m) (a b : ℕ) : Prop :=
  ∀ i j, d.filled i j → i < a ∧ j < b

def extend {a b m : ℕ} (d : Shape a b) (aIn : a ≤ m) (bIn : b ≤ m) : Shape m m where
  filled := d.filled
  bounds := by intro i j h; have lim := d.bounds h; exact ⟨by omega,by omega⟩
  lower := d.lower

def narrow {m a b : ℕ} (d : Shape m m) (bound : fits d a b) : Shape a b where
  filled := d.filled
  bounds := bound _ _
  lower := d.lower

def rowBand {m : ℕ} (u : ℕ) (d : Shape m m) : Prop :=
  ∀ i, m-u ≤ i → i < m → (∀ j, ¬d.filled i j) ∨ (∀ j, j < m → d.filled i j)

def colBand {m : ℕ} (v : ℕ) (d : Shape m m) : Prop := rowBand v (flip d)

def strip (m h : ℕ) (hm : h ≤ m) : Shape m m := extend (full h m) hm le_rfl

theorem strip_band {m h : ℕ} (hm : h ≤ m) (u : ℕ) : rowBand u (strip m h hm) := by
  intro i _ _
  by_cases hi : i < h
  · exact Or.inr (fun j hj => ⟨hi,hj⟩)
  · exact Or.inl (fun j yes => hi yes.1)

theorem fits_row {m a b : ℕ} (d : Shape m m) (bound : fits d a b) {u : ℕ} (au : a ≤ m-u) :
    rowBand u d := by
  intro i outer _
  exact Or.inl (fun j h => by have e := bound i j h; omega)

theorem fits_col {m a b : ℕ} (d : Shape m m) (bound : fits d a b) {v : ℕ} (bv : b ≤ m-v) :
    colBand v d := by
  intro j outer _
  exact Or.inl (fun i h => by have e := bound i j h; omega)

theorem full_rowBand (m u : ℕ) : rowBand u (full m m) := by
  intro i _ hi
  exact Or.inr (fun j hj => ⟨hi,hj⟩)

theorem full_colBand (m v : ℕ) : colBand v (full m m) := by
  intro j _ hj
  exact Or.inr (fun i hi => ⟨hi,hj⟩)

theorem band_strip {m u : ℕ} (d : Shape m m) (hu : u ≤ m) (band : rowBand u d)
    (large : ¬fits d (m-u) m) :
    ∃ h, m-u < h ∧ ∃ hm : h ≤ m, d=strip m h hm := by
  classical
  unfold fits at large
  push Not at large
  obtain ⟨i,j,yes,fail⟩ := large
  have bounds := d.bounds yes
  have outside : m-u ≤ i := by omega
  have fullRow := (band i outside bounds.1).resolve_left (fun none => none j yes)
  have positive : 0 < m := by omega
  have corner := fullRow (m-1) (by omega)
  let h := height d (m-1)
  have win : i < h := (mem_height d i (m-1)).mp corner
  have hm := height_le d (m-1)
  refine ⟨h,by omega,hm,?_⟩
  apply OddDiagrams.ext
  intro x y
  change d.filled x y ↔ x < h ∧ y < m
  constructor
  · intro xy
    have bb := d.bounds xy
    refine ⟨?_,bb.2⟩
    by_cases inner : x < m-u
    · omega
    · have row := (band x (by omega) bb.1).resolve_left (fun none => none y xy)
      exact (mem_height d x (m-1)).mp (row _ (by omega))
  · rintro ⟨xh,ym⟩
    exact d.lower le_rfl (by omega) ((mem_height d x (m-1)).mpr xh)

theorem band_both {m u v : ℕ} (d : Shape m m) (uPos : 0 < u) (vPos : 0 < v)
    (rows : rowBand u d) (cols : colBand v d) (proper : d ≠ full m m) :
    fits d (m-u) (m-v) := by
  intro i j h
  have bound := d.bounds h
  have no : ¬d.filled (m-1) (m-1) := fun x => proper (full_of_corner x)
  constructor
  · by_contra! atEnd
    have wholeRow := (rows i atEnd bound.1).resolve_left (fun none => none j h)
    have far := wholeRow (m-1) (by omega)
    have wholeCol := (cols (m-1) (by omega) (by omega)).resolve_left (fun none => none i far)
    exact no (wholeCol _ (by omega))
  · by_contra! atEnd
    have wholeCol := (cols j atEnd bound.2).resolve_left (fun none => none i h)
    have far := wholeCol (m-1) (by omega)
    have wholeRow := (rows (m-1) (by omega) (by omega)).resolve_left (fun none => none j far)
    exact no (wholeRow _ (by omega))

noncomputable def twoBands {m u v : ℕ} (hm : 0 < m) (up : 0 < u) (vp : 0 < v) :
    {d : Shape m m // rowBand u d ∧ colBand v d} ≃ Unit ⊕ Shape (m-u) (m-v) := by
  classical
  let forward (s : {d : Shape m m // rowBand u d ∧ colBand v d}) : Unit ⊕ Shape (m-u) (m-v) :=
    if h : s.val=full m m then Sum.inl () else Sum.inr (narrow s.val (band_both s.val up vp s.prop.1 s.prop.2 h))
  let back : Unit ⊕ Shape (m-u) (m-v) → {d : Shape m m // rowBand u d ∧ colBand v d}
    | .inl _ => ⟨full m m, full_rowBand m u,full_colBand m v⟩
    | .inr c =>
      let wider := extend c (Nat.sub_le ..) (Nat.sub_le ..)
      have inside : fits wider (m-u) (m-v) := fun _ _ h => c.bounds h
      ⟨wider,fits_row wider inside le_rfl,fits_col wider inside le_rfl⟩
  refine ⟨forward,back,?_,?_⟩
  · rintro ⟨d,h⟩
    change back (if _ : d=full m m then _ else _) = _
    split_ifs with e
    · exact Subtype.ext e.symm
    · exact Subtype.ext (OddDiagrams.ext fun _ _ => Iff.rfl)
  · rintro (_|c)
    · simp [forward,back]
    · let wide := extend c (Nat.sub_le (m:=u) (n:=m)) (Nat.sub_le (m:=v) (n:=m))
      have notFull : wide ≠ full m m := by
        intro e
        have yes : (full m m).filled (m-1) (m-1) := ⟨by omega,by omega⟩
        rw [← e] at yes
        have outer := c.bounds yes
        omega
      change (if _ : wide=full m m then _ else _) = _
      rw [dif_neg notFull]
      exact congrArg Sum.inr (OddDiagrams.ext fun _ _ => Iff.rfl)

theorem two_band_card {m u v : ℕ} (hm : 0 < m) (up : 0 < u) (vp : 0 < v) :
    Nat.card {d : Shape m m // rowBand u d ∧ colBand v d} =
    1+((m-u)+(m-v)).choose (m-u) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (twoBands hm up vp), Fintype.card_sum, Fintype.card_unit, OddDiagrams.card]

theorem height_strip {m h : ℕ} (hm : 0 < m) (small : h ≤ m) :
    lastHeight (strip m h small) = h := by
  apply height_eq
  intro i
  change (i < h ∧ m-1 < m) ↔ i < h
  omega

theorem canonical_strip {m u : ℕ} (hm : 0 < m) (hu : u ≤ m) {d : Shape m m}
    (band : rowBand u d) (large : ¬fits d (m-u) m) :
    m-u < lastHeight d ∧ d=strip m (lastHeight d) (height_le d (m-1)) := by
  obtain ⟨h,bound,hm',reco⟩ := band_strip d hu band large
  subst d
  have eq := height_strip hm hm'
  refine ⟨by omega,?_⟩
  apply OddDiagrams.ext
  intro i j
  change (i < h ∧ j < m) ↔ (i < lastHeight (strip m h hm') ∧ j < m)
  rw [eq]

noncomputable def oneBand {m u : ℕ} (hm : 0 < m) (hu : u ≤ m) :
    {d : Shape m m // rowBand u d} ≃ Shape (m-u) m ⊕ Fin u := by
  classical
  let extendSmall (c : Shape (m-u) m) := extend c (Nat.sub_le ..) le_rfl
  let size (f : Fin u) := m-u+f.val+1
  have sizeBound (f : Fin u) : size f ≤ m := by dsimp [size]; omega
  let forward (s : {d : Shape m m // rowBand u d}) : Shape (m-u) m ⊕ Fin u :=
    if h : fits s.val (m-u) m then .inl (narrow s.val h) else
      .inr ⟨lastHeight s.val-(m-u)-1, by
        have bound := height_le s.val (m-1)
        change lastHeight s.val ≤ m at bound
        have bigger := (canonical_strip hm hu s.prop h).1
        omega⟩
  let back : Shape (m-u) m ⊕ Fin u → {d : Shape m m // rowBand u d}
    | .inl c => ⟨extendSmall c, fits_row _ (b:=m) (fun _ _ h => c.bounds h) le_rfl⟩
    | .inr f => ⟨strip m (size f) (sizeBound f),strip_band _ u⟩
  refine ⟨forward,back,?_,?_⟩
  · rintro ⟨d,b⟩
    change back (if _ : fits d (m-u) m then _ else _) = _
    split_ifs with h
    · exact Subtype.ext (OddDiagrams.ext fun _ _ => Iff.rfl)
    · have cc := canonical_strip hm hu b h
      apply Subtype.ext
      have lens : m-u+(lastHeight d-(m-u)-1)+1 = lastHeight d := by omega
      apply OddDiagrams.ext
      intro i j
      have eq := Iff.of_eq (congrArg (fun z : Shape m m => z.filled i j) cc.2.symm)
      change (i < m-u+(lastHeight d-(m-u)-1)+1 ∧ j < m) ↔ d.filled i j
      rw [lens]
      exact eq
  · rintro (c|f)
    · have fit : fits (extendSmall c) (m-u) m := fun _ _ h => c.bounds h
      change (if _ : fits (extendSmall c) (m-u) m then _ else _) = _
      rw [dif_pos fit]
      exact congrArg Sum.inl (OddDiagrams.ext fun _ _ => Iff.rfl)
    · let wide := strip m (size f) (sizeBound f)
      have outside : ¬fits wide (m-u) m := by
        intro h
        have white : wide.filled (m-u) 0 := ⟨by dsimp [size]; omega,hm⟩
        have loc := h _ _ white
        omega
      change (if _ : fits wide (m-u) m then _ else _) = _
      rw [dif_neg outside]
      apply congrArg Sum.inr
      apply Fin.ext
      change lastHeight wide-(m-u)-1 = f.val
      have eq := height_strip hm (sizeBound f)
      change lastHeight wide=size f at eq
      rw [eq]; dsimp [size]; omega

theorem one_band_card {m u : ℕ} (hm : 0 < m) (hu : u ≤ m) :
    Nat.card {d : Shape m m // rowBand u d} = ((m-u)+m).choose (m-u) + u := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (oneBand hm hu), Fintype.card_sum,
    Fintype.card_fin,OddDiagrams.card]

end OddAxisBands
