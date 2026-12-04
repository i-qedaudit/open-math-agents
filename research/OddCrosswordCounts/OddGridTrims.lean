import OddGridProfiles
import OddAxisBands
import OddCenterCount

/-! Classify the reduced-radius white-axis strata directly from the row profiles. -/
namespace OddGridTrims
open OddGridProfiles OddDiagrams OddBorders OddAxisBands OddPairWords OddBaseCount OddCenterCount

theorem width_antitone {a b : ℕ} (d : Shape a b) {i j : ℕ} (ij : i ≤ j) : width d j ≤ width d i := by
  by_contra! no
  have cell := (mem_width d j (width d i)).mpr no
  have lower := d.lower ij le_rfl cell
  exact (Nat.lt_irrefl _) ((mem_width d i _).mp lower)

theorem full_width_at {m i : ℕ} (hi : i < m) : width (full m m) i = m := by
  apply width_eq
  intro j
  change (i < m ∧ j < m) ↔ j < m
  simp [hi]

theorem unchanged {m : ℕ} (hm : 0 < m) (a b : Shape m m) :
    profile a b m ↔ m-1 ≤ lastWidth a + lastWidth b := by
  constructor
  · intro h
    have last := h (m-1) (by omega)
    simp only [decide_eq_true (show m-1 < m by omega),lineRule,if_true] at last
    change m-1 ≤ width a (m-1)+width b (m-1)
    omega
  · intro last i im
    have left := width_antitone a (show i ≤ m-1 by omega)
    have right := width_antitone b (show i ≤ m-1 by omega)
    change m-1 ≤ width a (m-1)+width b (m-1) at last
    simp [lineRule,im]
    omega

theorem band_width {m u : ℕ} (d : Shape m m) : rowBand u d ↔
    ∀ i, m-u ≤ i → i < m → width d i=0 ∨ width d i=m := by
  constructor
  · intro band i bound im
    rcases band i bound im with no|yes
    · left
      apply width_eq
      intro j
      exact iff_of_false (no j) (Nat.not_lt_zero j)
    · right
      apply width_eq
      intro j
      exact ⟨fun h => (d.bounds h).2,yes j⟩
  · intro hyp i bound im
    rcases hyp i bound im with no|yes
    · left
      intro j h
      have v := (mem_width d i j).mp h
      omega
    · right
      intro j jm
      exact (mem_width d i j).mpr (by omega)

theorem trimmed {m u : ℕ} (hm : 0 < m) (up : 0 < u) (a b : Shape m m) :
    profile a b (m-u) ↔
      (a=full m m ∨ b=full m m) ∧ rowBand u a ∧ rowBand u b := by
  constructor
  · intro prof
    have sides (i : ℕ) (o : m-u ≤ i) (hi : i < m) : splitHalves m (width a i) (width b i) := by
      have h := prof i hi
      simpa [lineRule,show ¬i < m-u by omega] using h
    have last := sides (m-1) (by omega) (by omega)
    change (lastWidth a=0 ∨ lastWidth a=m) ∧ (lastWidth b=0 ∨ lastWidth b=m) ∧
      (0 < lastWidth a ∨ 0 < lastWidth b) at last
    refine ⟨?_,(band_width a).mpr (fun i o hi => (sides i o hi).1),
      (band_width b).mpr (fun i o hi => (sides i o hi).2.1)⟩
    by_contra! neither
    have pa := proper_edges a neither.1
    have pb := proper_edges b neither.2
    omega
  · rintro ⟨which,aa,bb⟩ i hi
    have whole : width a i=m ∨ width b i=m := by
      rcases which with rfl|rfl
      · exact Or.inl (full_width_at hi)
      · exact Or.inr (full_width_at hi)
    by_cases early : i < m-u
    · simp [lineRule,early]
      omega
    · have ah := (band_width a).mp aa i (by omega) hi
      have bh := (band_width b).mp bb i (by omega) hi
      simp only [lineRule,decide_eq_false early,Bool.false_eq_true,if_false,splitHalves]
      exact ⟨ah,bh,by omega⟩

theorem flip_full_iff {m : ℕ} (d : Shape m m) : flip d=full m m ↔ d=full m m := by
  constructor
  · intro h
    apply OddDiagrams.ext
    intro i j
    have e := Iff.of_eq (congrArg (fun z : Shape m m => z.filled j i) h)
    change d.filled i j ↔ j < m ∧ i < m at e
    change d.filled i j ↔ i < m ∧ j < m
    tauto
  · rintro rfl
    apply OddDiagrams.ext
    intro i j
    exact and_comm

abbrev WhiteFamily (m u v : ℕ) := {p : Shape m m × Shape m m //
  profile p.1 p.2 (m-u) ∧ profile (flip p.1) (flip p.2) (m-v)}

theorem full_axes_iff {m : ℕ} (hm : 0 < m) (a b : Shape m m) :
    profile a b m ∧ profile (flip a) (flip b) m ↔ compatible a b := by
  rw [unchanged hm,unchanged hm]
  rfl

noncomputable def noTrim {m : ℕ} (hm : 0 < m) : WhiteFamily m 0 0 ≃ Pairs m :=
  Equiv.subtypeEquivRight fun p => by simpa only [Nat.sub_zero] using full_axes_iff hm p.1 p.2

abbrev WithFull {m : ℕ} (P : Shape m m → Prop) := {p : Shape m m × Shape m m //
  (p.1=full m m ∨ p.2=full m m) ∧ P p.1 ∧ P p.2}

noncomputable def rowTrim {m u : ℕ} (hm : 0 < m) (up : 0 < u) :
    WhiteFamily m u 0 ≃ WithFull (rowBand (m:=m) u) := by
  apply Equiv.subtypeEquivRight
  rintro ⟨a,b⟩
  simp only [Nat.sub_zero,trimmed hm up,unchanged hm]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    change m-1 ≤ lastHeight a+lastHeight b
    rcases h.1 with rfl|rfl <;> rw [height_full hm] <;> omega

noncomputable def colTrim {m v : ℕ} (hm : 0 < m) (vp : 0 < v) :
    WhiteFamily m 0 v ≃ WithFull (colBand (m:=m) v) := by
  apply Equiv.subtypeEquivRight
  rintro ⟨a,b⟩
  simp only [Nat.sub_zero,trimmed hm vp,unchanged hm,flip_full_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rcases h.1 with rfl|rfl <;> rw [width_full hm] <;> omega

noncomputable def bothTrim {m u v : ℕ} (hm : 0 < m) (up : 0 < u) (vp : 0 < v) :
    WhiteFamily m u v ≃ WithFull (fun d : Shape m m => rowBand u d ∧ colBand v d) := by
  apply Equiv.subtypeEquivRight
  rintro ⟨a,b⟩
  simp only [trimmed hm up,trimmed hm vp,flip_full_iff]
  change ((_ ∨ _) ∧ _ ∧ _) ∧ ((_ ∨ _) ∧ colBand v a ∧ colBand v b) ↔
    (_ ∨ _) ∧ (_ ∧ colBand v a) ∧ (_ ∧ colBand v b)
  tauto

end OddGridTrims
