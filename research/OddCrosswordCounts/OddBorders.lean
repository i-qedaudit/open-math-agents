import OddDiagrams

/-! Outside widths, full strips, and the two free margins of a nonfull quadrant. -/
namespace OddBorders
open OddDiagrams

noncomputable def lastWidth {m : ℕ} (d : Shape m m) : ℕ := width d (m-1)
noncomputable def lastHeight {m : ℕ} (d : Shape m m) : ℕ := height d (m-1)

theorem width_eq {a b i k : ℕ} (d : Shape a b) (h : ∀ j, d.filled i j ↔ j < k) :
    width d i = k := by
  have atWidth := (mem_width d i (width d i)).symm.trans (h _)
  have atK := (mem_width d i k).symm.trans (h k)
  omega

theorem height_eq {a b j k : ℕ} (d : Shape a b) (h : ∀ i, d.filled i j ↔ i < k) :
    height d j = k := width_eq (flip d) h

theorem width_full {m : ℕ} (hm : 0 < m) : lastWidth (full m m) = m := by
  apply width_eq
  intro j
  change (m-1 < m ∧ j < m) ↔ j < m
  omega

theorem height_full {m : ℕ} (hm : 0 < m) : lastHeight (full m m) = m := by
  apply height_eq
  intro i
  change (i < m ∧ m-1 < m) ↔ i < m
  omega

theorem full_of_corner {m : ℕ} {d : Shape m m} (corner : d.filled (m-1) (m-1)) :
    d = full m m := by
  apply OddDiagrams.ext
  intro i j
  exact ⟨d.bounds,fun bounds => d.lower (by change i < m ∧ j < m at bounds; omega)
    (by change i < m ∧ j < m at bounds; omega) corner⟩

theorem proper_edges {m : ℕ} (d : Shape m m) (proper : d ≠ full m m) :
    lastWidth d < m ∧ lastHeight d < m := by
  have no : ¬d.filled (m-1) (m-1) := fun h => proper (full_of_corner h)
  have w := (mem_width d (m-1) (m-1)).not.mp no
  have h := (mem_height d (m-1) (m-1)).not.mp no
  have pos : 0 < m := by
    by_contra! zero
    apply proper
    apply OddDiagrams.ext
    intro i j
    exact iff_of_false (fun c => by have b := d.bounds c; omega)
      (fun c => by change i < m ∧ j < m at c; omega)
  change width d (m-1) < m ∧ height d (m-1) < m
  omega

theorem fit {m : ℕ} (d : Shape m m) (proper : d ≠ full m m) :
    frame m m (lastHeight d) (lastWidth d)
        (crop d (lastHeight d) (lastWidth d) (m-1-lastHeight d) (m-1-lastWidth d)) = d := by
  let r := lastHeight d
  let p := lastWidth d
  have edges := proper_edges d proper
  have left (i : ℕ) : d.filled i (m-1) ↔ i < r := mem_height d i _
  have bottom (j : ℕ) : d.filled (m-1) j ↔ j < p := mem_width d _ j
  apply OddDiagrams.ext
  intro i j
  change (i < m ∧ j < m ∧ (i < r ∨ j < p ∨
    (i-r < m-1-r ∧ j-p < m-1-p ∧ d.filled (r+(i-r)) (p+(j-p))))) ↔ d.filled i j
  constructor
  · rintro ⟨ib,jb,near|near|core⟩
    · exact d.lower le_rfl (by omega) ((left i).mpr near)
    · exact d.lower (by omega) le_rfl ((bottom j).mpr near)
    · exact d.lower (by omega) (by omega) core.2.2
  · intro h
    have bounds := d.bounds h
    refine ⟨bounds.1,bounds.2,?_⟩
    by_cases ri : i < r
    · exact Or.inl ri
    by_cases cj : j < p
    · exact Or.inr (Or.inl cj)
    have notLastI : i ≠ m-1 := by rintro rfl; exact cj ((bottom j).mp h)
    have notLastJ : j ≠ m-1 := by rintro rfl; exact ri ((left i).mp h)
    have ir : r+(i-r)=i := by omega
    have jp : p+(j-p)=j := by omega
    exact Or.inr (Or.inr ⟨by omega,by omega,by simpa [ir,jp] using h⟩)

theorem frame_edges {m u v a b : ℕ} (d : Shape a b) (hu : u+a+1=m) (hv : v+b+1=m) :
    lastWidth (frame m m u v d) = v ∧ lastHeight (frame m m u v d) = u := by
  constructor
  · apply width_eq
    intro j
    change (m-1 < m ∧ j < m ∧ (m-1 < u ∨ j < v ∨ d.filled (m-1-u) (j-v))) ↔ j < v
    constructor
    · rintro ⟨_,_,h|h|h⟩
      · omega
      · exact h
      · have out := d.bounds h
        omega
    · intro h
      exact ⟨by omega,by omega,Or.inr (Or.inl h)⟩
  · apply height_eq
    intro i
    change (i < m ∧ m-1 < m ∧ (i < u ∨ m-1 < v ∨ d.filled (i-u) (m-1-v))) ↔ i < u
    constructor
    · rintro ⟨_,_,h|h|h⟩
      · exact h
      · omega
      · have out := d.bounds h
        omega
    · intro h
      exact ⟨by omega,by omega,Or.inl h⟩

/-- Nonfull diagrams with prescribed outside margins are counted by an unconstrained rectangle. -/
noncomputable def fiber {m x y : ℕ} (hx : x < m) (hy : y < m) :
    {d : Shape m m // lastWidth d=m-1-x ∧ lastHeight d=m-1-y} ≃ Shape y x := by
  let p := m-1-x
  let r := m-1-y
  have wx : p+x+1=m := by dsimp [p]; omega
  have hy' : r+y+1=m := by dsimp [r]; omega
  refine {
    toFun := fun d => crop d.val r p y x
    invFun := fun d => ⟨frame m m r p d,frame_edges d hy' wx⟩
    left_inv := ?_
    right_inv := fun d => crop_frame d (by omega) (by omega) }
  rintro ⟨d,wp,hr⟩
  apply Subtype.ext
  have proper : d ≠ full m m := by
    rintro rfl
    rw [width_full (by omega)] at wp
    omega
  have reco := fit d proper
  rw [wp,hr] at reco
  change frame m m r p (crop d r p y x) = d
  apply OddDiagrams.ext
  intro i j
  have e := Iff.of_eq (congrArg (fun z : Shape m m => z.filled i j) reco)
  have ex : m-1-(m-1-x)=x := by omega
  have ey : m-1-(m-1-y)=y := by omega
  simpa only [frame,crop,ex,ey,p,r] using e

theorem fiber_card {m x y : ℕ} (hx : x < m) (hy : y < m) :
    Fintype.card {d : Shape m m // lastWidth d=m-1-x ∧ lastHeight d=m-1-y}
      = (x+y).choose x := by
  classical
  rw [Fintype.card_congr (fiber hx hy), OddDiagrams.card, Nat.choose_symm_add, Nat.add_comm]

end OddBorders
