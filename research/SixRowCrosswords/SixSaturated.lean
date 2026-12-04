import FerlandBounds

/-! Exact placement of the scarce separators on a maximal row with one spare square. -/
namespace SixSaturated
open RectLines WeakLines Finset

theorem line_cap {n : ℕ} {w : Line} (ok : Minimum 3 n w) : count n w ≤ (n+1)/4 := by
  by_contra! tooMany
  obtain ⟨f,mem,order⟩ := ordered ok
  have distance := order 0 ((n+1)/4) (by omega)
  simp only [Nat.zero_add] at distance
  have last := (ok _ (mem _ tooMany)).1
  omega

theorem positions {b : ℕ} {w : Line} (ok : Minimum 3 (4*b) w) (sat : count (4*b) w=b) :
    ∃ f : ℕ → ℕ, ∀ j<b, f j ∈ starts (4*b) w ∧ 4*j ≤ f j ∧ f j ≤ 4*j+1 := by
  obtain ⟨f,mem,order⟩ := ordered ok
  rw [sat] at mem order
  refine ⟨f,?_⟩
  intro j hj
  have lo := order 0 j (by omega)
  simp only [Nat.zero_add] at lo
  have hi := order j (b-1-j) (by omega)
  rw [show j+(b-1-j)=b-1 by omega] at hi
  have fit := (ok _ (mem (b-1) (by omega))).1
  exact ⟨mem j hj,by omega,by omega⟩

theorem ordinary_white {b i : ℕ} {w : Line} (ok : Minimum 3 (4*b) w) (sat : count (4*b) w=b)
    (hi : i<4*b) (ordinary : i%4=1 ∨ i%4=2) : w i=true := by
  obtain ⟨f,profile⟩ := positions ok sat
  obtain ⟨start,lo,up⟩ := profile (i/4) (by omega)
  exact (ok _ start).2 i (by omega) (by omega)

theorem pair_black {b t : ℕ} {w : Line} (ok : Minimum 3 (4*b) w) (sat : count (4*b) w=b)
    (ht : 1 ≤ t) (tb : t<b) : w (4*t-1)=false ∨ w (4*t)=false := by
  obtain ⟨f,profile⟩ := positions ok sat
  obtain ⟨start,lo,up⟩ := profile t tb
  obtain ⟨_,_,zero|black⟩ := mem_starts.mp start
  · omega
  · rcases (show f t-1=4*t-1 ∨ f t-1=4*t by omega) with eq|eq
    · exact Or.inl (eq ▸ black)
    · exact Or.inr (eq ▸ black)

def interiorBlacks (n : ℕ) (w : Line) : Finset ℕ := (range n).filter (fun i => 0 < i ∧ i + 1 < n ∧ w i = false)

theorem clue_interior (n : ℕ) (w : Line) : count n w ≤ (interiorBlacks n w).card+1 := by
  let a := if w 0 then 0 else 1
  let B := interiorBlacks n w
  have sub : starts n w ⊆ insert a (B.image Nat.succ) := by
    intro s hs
    obtain ⟨sn,white,first|black⟩ := mem_starts.mp hs
    · subst s; simp [a,white]
    · by_cases z : s=0
      · subst s; simp [a,white]
      by_cases one : s=1
      · subst s; simp only [Nat.reduceSub] at black
        simp [a,black]
      · apply mem_insert_of_mem
        have member : s-1 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,black⟩
        exact mem_image.mpr ⟨s-1,member,by omega⟩
  have le := card_le_card sub
  have ins := card_insert_le a (B.image Nat.succ)
  have im := card_image_le (s:=B) (f:=Nat.succ)
  change (starts n w).card ≤ B.card+1
  omega

end SixSaturated
