import SixFoldLines

/-! Horizontal row checks in the transfer calculation agree with Ferland's minimum run length. -/
namespace SixFoldRead
open SixFoldLines WeakLines

def cell (l : List Bool) (j : ℕ) := l[j]?.getD false
def prior (v : Bool) (l : List Bool) : ℕ → Bool
  | 0 => v
  | j+1 => cell l j

theorem cell_cons (v : Bool) (l : List Bool) (j : ℕ) : cell (v::l) (j+1)=cell l j := rfl
theorem prior_cons (v u : Bool) (l : List Bool) (j : ℕ) : prior v (u::l) (j+1)=prior u l j := by
  cases j <;> rfl

theorem needed (l : List Bool) : begins 2 l ↔ cell l 0=true ∧ cell l 1=true := by
  cases l with
  | nil => simp [begins,cell]
  | cons v l => cases l <;> simp [begins,cell]

theorem inspect (v : Bool) (l : List Bool) : checked v l ↔
    ∀ j<l.length, prior v l j=false → cell l j=true → cell l (j+1)=true ∧ cell l (j+2)=true := by
  induction l generalizing v with
  | nil => simp [checked]
  | cons u l ih =>
    rw [checked,needed,ih]
    constructor
    · rintro ⟨head,rest⟩ j bound prev white
      cases j with
      | zero => exact head prev white
      | succ j => exact rest j (by simpa using bound) ((prior_cons ..).symm ▸ prev) white
    · intro h
      refine ⟨h 0 (by simp),?_⟩
      intro j hj prev white
      apply h (j+1) (by simpa using hj) _ white
      simpa only [prior_cons] using prev

theorem before (v : Bool) (l : List Bool) (j : ℕ) (h : v=false) :
    prior v l j=false ↔ j=0 ∨ cell l (j-1)=false := by
  cases j <;> simp [prior,h]

theorem in_range {l : List Bool} {j : ℕ} (h : cell l j=true) : j<l.length := by
  by_contra! bad
  simp [cell,List.getElem?_eq_none bad] at h

theorem minimum (l : List Bool) : legal 0 l ↔ RectLines.Minimum 3 l.length (cell l) := by
  simp only [from_left,if_true,true_and,inspect]
  constructor
  · intro h j hs
    obtain ⟨inside,white,start⟩ := mem_starts.mp hs
    obtain ⟨one,two⟩ := h j inside ((before false l j rfl).mpr start) white
    have bound := in_range two
    refine ⟨by omega,?_⟩
    intro i lo hi
    rcases (show i=j ∨ i=j+1 ∨ i=j+2 by omega) with rfl|rfl|rfl
    · exact white
    · exact one
    · exact two
  · intro h j hj prev white
    have hs := mem_starts.mpr ⟨hj,white,(before false l j rfl).mp prev⟩
    exact ⟨(h j hs).2 _ (by omega) (by omega),(h j hs).2 _ (by omega) (by omega)⟩

def entries (p : Bool) : List Bool → ℕ
  | [] => 0
  | v::l => (if p=false ∧ v=true then 1 else 0)+entries v l

theorem sum_starts (p : Bool) (l : List Bool) : entries p l=
    ∑ j ∈ Finset.range l.length, (if prior p l j=false ∧ cell l j=true then 1 else 0) := by
  induction l generalizing p with
  | nil => simp [entries]
  | cons v l ih =>
    simp only [List.length_cons,Finset.sum_range_succ',prior_cons,cell_cons,entries,ih v]
    exact Nat.add_comm ..

theorem count (l : List Bool) : entries false l=WeakLines.count l.length (cell l) := by
  rw [sum_starts,WeakLines.count,starts,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [before false l j rfl,and_comm]

end SixFoldRead
