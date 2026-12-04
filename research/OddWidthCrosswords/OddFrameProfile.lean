import SixBandProfile

/-! A saturated row of length four times s plus five has two spare cells.
    Its white cells at positions 4i+2 are forced. -/
namespace OddFrameProfile
open RigidityProfile BlackBands RectLines
open WeakLines (Line starts count mem_starts)

def width (s : ℕ) := 4*s+5
def padded (n : ℕ) (w : Line) : Line := fun j => if j<n then w j else false

theorem pad_starts (n : ℕ) (w : Line) : starts (n+1) (padded n w)=starts n w := by
  ext j
  rw [mem_starts,mem_starts]
  constructor
  · rintro ⟨_,live,prev⟩
    have hj : j<n := by by_contra bad; simp [padded,bad] at live
    refine ⟨hj,by simpa [padded,hj] using live,?_⟩
    rcases prev with zero|dark
    · exact Or.inl zero
    · exact Or.inr (by simpa [padded,show j-1<n by omega] using dark)
  · rintro ⟨hj,live,prev⟩
    refine ⟨by omega,by simpa [padded,hj] using live,?_⟩
    rcases prev with zero|dark
    · exact Or.inl zero
    · exact Or.inr (by simpa [padded,show j-1<n by omega] using dark)

theorem pad_minimum (n : ℕ) (w : Line) :
    Minimum 3 (n+1) (padded n w) ↔ Minimum 3 n w := by
  constructor
  · intro ok j hj
    have start : j ∈ starts (n+1) (padded n w) := pad_starts n w ▸ hj
    obtain ⟨_,white⟩ := ok j start
    have bound := (mem_starts.1 hj).1
    have ends : j+3 ≤ n := by
      by_contra! bad
      have conflict := white n (by omega) bad
      simp [padded] at conflict
    exact ⟨ends,fun t lo hi => by simpa [padded,show t<n by omega] using white t lo hi⟩
  · intro ok j hj
    rw [pad_starts] at hj
    obtain ⟨ends,white⟩ := ok j hj
    exact ⟨by omega,fun t lo hi => by simpa [padded,show t<n by omega] using white t lo hi⟩

def Describes {s : ℕ} (p : Profile s) (w : Line) :=
  (∀ i ≤ s, p.last i ≤ 2) ∧ ∀ j<width s,
    w j=true ↔ ∃ i ≤ s, 4*i+p.first i ≤ j ∧ j<4*i+3+p.last i

theorem to_padded {s : ℕ} {p : Profile s} {w : Line} (h : Describes p w) :
    Reads p (padded (width s) w) := by
  intro j _
  by_cases hj : j<width s
  · simpa [padded,hj] using h.2 j hj
  · simp only [padded,if_neg hj,Bool.false_eq_true,false_iff]
    rintro ⟨i,hi,_,up⟩
    have b := h.1 i hi
    unfold width at hj
    omega

theorem row_profile {s : ℕ} {w : Line} :
    (Minimum 3 (width s) w ∧ count (width s) w=s+1) ↔ ∃ p : Profile s, Describes p w := by
  have size : dim s=width s+1 := by unfold dim width; omega
  have same : count (dim s) (padded (width s) w)=count (width s) w := by
    unfold count
    rw [size,pad_starts]
  constructor
  · rintro ⟨ok,sat⟩
    have minLong : Minimum 3 (dim s) (padded (width s) w) := size ▸ (pad_minimum ..).2 ok
    obtain ⟨p,reads⟩ := exists_profile minLong (same.trans sat)
    have tail : p.last s ≤ 2 := by
      by_contra! large
      have room := p.room s le_rfl
      have bound : width s<dim s := by omega
      have white := (reads (width s) bound).2 ⟨s,le_rfl,by unfold width; omega,by unfold width; omega⟩
      simp [padded] at white
    refine ⟨p,?_,fun j hj => by simpa [padded,hj] using reads j (by omega)⟩
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact (p.gap i lt).trans ((p.ordered (i:=i+1) (j:=s) (by omega) le_rfl).trans tail)
    · exact tail
  · rintro ⟨p,h⟩
    obtain ⟨ok,sat⟩ := RigidityRuns.realize (to_padded h)
    rw [size] at ok
    exact ⟨(pad_minimum ..).1 ok,same ▸ sat⟩

theorem anchor {s i : ℕ} {p : Profile s} {w : Line} (h : Describes p w) (hi : i ≤ s) :
    w (4*i+2)=true := by
  have u := h.1 i hi
  have a := (p.room i hi).1
  exact (h.2 _ (by unfold width; omega)).2 ⟨i,hi,by omega,by omega⟩

end OddFrameProfile
