import RigidityProfile
import BlackLower

/-! Keeping the seven cells at either end of a long saturated line preserves its possible run profiles. -/
namespace RigidityProjection
open RigidityProfile BlackBands FerlandBounds RectGrid
open WeakGrid (Board transpose)
open WeakLines (Line)

/-- A size with one band has length ten. All larger sizes retain two bands. -/
def kept (s : ℕ) := min s 2
def embed (s j : ℕ) := if j<7 then j else j+4*(s-2)
def restrictBoard (r s : ℕ) (g : Board) : Board := fun i j => g (embed r i) (embed s j)

theorem embed_one (j : ℕ) : embed 1 j=j := by unfold embed; split <;> omega
theorem embed_bound {s j : ℕ} (hj : j<dim (kept s)) : embed s j<dim s := by
  unfold embed dim kept at *
  split <;> omega
theorem embed_mirror {s j : ℕ} (hj : j<dim (kept s)) :
    embed s (dim (kept s)-1-j)=dim s-1-embed s j := by
  unfold embed kept dim at *
  split_ifs <;> omega
theorem restrict_turn {r s : ℕ} {g : Board} (turn : Symmetric (dim r) (dim s) g) :
    Symmetric (dim (kept r)) (dim (kept s)) (restrictBoard r s g) := by
  intro i hi j hj
  unfold restrictBoard
  rw [embed_mirror hi,embed_mirror hj]
  exact turn _ (embed_bound hi) _ (embed_bound hj)

/-- The reduced middle run keeps the start from the first inner run and the end from the last. -/
def shorten {t : ℕ} (p : Profile (t+2)) : Profile 2 where
  first i := if i=0 then p.first 0 else if i=1 then p.first 1 else p.first (t+2)
  last i := if i=0 then p.last 0 else if i=1 then p.last (t+1) else p.last (t+2)
  room := by
    intro i hi
    interval_cases i
    · exact p.room 0 (by omega)
    · exact ⟨p.ordered (by omega) (by omega),(p.room (t+1) (by omega)).2⟩
    · exact p.room (t+2) le_rfl
  gap := by
    intro i hi
    interval_cases i
    · exact p.gap 0 (by omega)
    · exact p.gap (t+1) (by omega)

theorem shorten_reads {t : ℕ} {p : Profile (t+2)} {w : Line} (reads : Reads p w) :
    Reads (shorten p) (fun j => w (embed (t+2) j)) := by
  intro j hj
  have small : j<14 := hj
  have inside : embed (t+2) j<dim (t+2) := embed_bound (s:=t+2) (by simpa [kept,dim] using small)
  rw [reads _ inside]
  have a0 := p.room 0 (by omega)
  have a1 := p.room 1 (by omega)
  have al := p.room (t+1) (by omega)
  have az := p.room (t+2) le_rfl
  by_cases front : j<7
  · simp only [embed,if_pos front]
    constructor
    · rintro ⟨i,hi,lo,up⟩
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact ⟨0,by decide,lo,up⟩
      · exact ⟨1,by decide,lo,by change j<4*1+3+p.last (t+1); omega⟩
    · rintro ⟨i,hi,lo,up⟩
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact ⟨0,by omega,lo,up⟩
      · exact ⟨1,by omega,lo,by omega⟩
  · simp only [embed,if_neg front,show t+2-2=t by omega]
    constructor
    · rintro ⟨i,hi,lo,up⟩
      have b := p.room i hi
      rcases (show i=t+1 ∨ i=t+2 by omega) with rfl|rfl
      · refine ⟨1,by decide,?_,?_⟩
        · change 4*1+p.first 1 ≤ j; omega
        · change j<4*1+3+p.last (t+1); omega
      · refine ⟨2,by decide,?_,?_⟩
        · change 4*2+p.first (t+2) ≤ j; omega
        · change j<4*2+3+p.last (t+2); omega
    · rintro ⟨i,hi,lo,up⟩
      interval_cases i
      · change j<4*0+3+p.last 0 at up
        omega
      · change j<4*1+3+p.last (t+1) at up
        exact ⟨t+1,by omega,by omega,by omega⟩
      · change 4*2+p.first (t+2) ≤ j at lo
        change j<4*2+3+p.last (t+2) at up
        exact ⟨t+2,le_rfl,by omega,by omega⟩

theorem profile_of_projection {s : ℕ} {w : Line} (hs : 1 ≤ s)
    (legal : RectLines.Minimum 3 (dim s) w) (full : WeakLines.count (dim s) w=s+1) :
    ∃ q : Profile (kept s), Reads q (fun j => w (embed s j)) := by
  obtain ⟨p,hp⟩ := exists_profile legal full
  cases s with
  | zero => omega
  | succ s =>
    cases s with
    | zero =>
      refine ⟨p,?_⟩
      intro j hj
      change w (embed 1 j)=true ↔ _
      rw [embed_one]
      exact hp j hj
    | succ t =>
      rw [show kept (t+1+1)=2 by unfold kept; omega]
      exact ⟨shorten p,shorten_reads hp⟩

structure SmallProfiles (r s : ℕ) (g : Board) : Prop where
  rows : ∀ i<dim (kept r), ∃ p : Profile (kept s), Reads p (g i)
  cols : ∀ j<dim (kept s), ∃ p : Profile (kept r), Reads p (transpose g j)
  turn : Symmetric (dim (kept r)) (dim (kept s)) g

theorem optimum_projection {r s : ℕ} {g : Board} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (rules : Rules (dim r) (dim s) g) (opt : clues (dim r) (dim s) g=target (r+1) (s+1)) :
    SmallProfiles r s (restrictBoard r s g) := by
  have rows := BlackLower.saturated rules.three opt
  have alt : clues (dim s) (dim r) (transpose g)=target (s+1) (r+1) :=
    (Nat.add_comm ..).trans (opt.trans (Nat.add_comm ..))
  have cols := BlackLower.saturated (legal_transpose rules.three) alt
  constructor
  · intro i hi
    exact profile_of_projection hs (rules.three.1 _ (embed_bound hi)) (rows _ (embed_bound hi))
  · intro j hj
    exact profile_of_projection hr (rules.three.2 _ (embed_bound hj)) (cols _ (embed_bound hj))
  · exact restrict_turn rules.turn

end RigidityProjection
