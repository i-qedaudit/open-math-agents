import RectLines

/-! Isolated interior black cells give one more white run than black cells. -/
namespace FerlandHoles
open Finset WeakLines RectLines

def line (B : Finset ℕ) : Line := fun i => decide (i ∉ B)

theorem starts_eq {n : ℕ} {B : Finset ℕ} (hn : 3 ≤ n)
    (room : ∀ i ∈ B, 3 ≤ i ∧ i+4 ≤ n) (gap : ∀ i ∈ B, ∀ j ∈ B, i<j → i+4 ≤ j) :
    starts n (line B)=insert 0 (B.image Nat.succ) := by
  ext s
  rw [mem_starts,mem_insert,mem_image]
  simp only [line,decide_eq_true_eq,decide_eq_false_iff_not,not_not]
  constructor
  · rintro ⟨_,_,hs|hs⟩
    · exact Or.inl hs
    · by_cases zero : s=0
      · exact Or.inl zero
      · exact Or.inr ⟨s-1,hs,by omega⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨by omega,fun h => by have := (room _ h).1; omega,Or.inl rfl⟩
    · have h := room _ hi
      exact ⟨by omega,fun h' => by have := gap i hi (i+1) h' (by omega); omega,Or.inr (by simpa using hi)⟩

theorem profile {n : ℕ} {B : Finset ℕ} (hn : 3 ≤ n)
    (room : ∀ i ∈ B, 3 ≤ i ∧ i+4 ≤ n) (gap : ∀ i ∈ B, ∀ j ∈ B, i<j → i+4 ≤ j) :
    Minimum 3 n (line B) ∧ count n (line B)=B.card+1 := by
  have shape := starts_eq hn room gap
  constructor
  · intro s hs
    rw [shape,mem_insert,mem_image] at hs
    rcases hs with rfl|⟨i,hi,rfl⟩
    · refine ⟨hn,?_⟩
      intro j _ hj
      simp only [line,decide_eq_true_eq]
      exact fun h => by have := (room _ h).1; omega
    · refine ⟨(room _ hi).2,?_⟩
      intro j lo up
      simp only [line,decide_eq_true_eq]
      exact fun h => by have := gap i hi j h (by omega); omega
  · have zero : 0 ∉ B.image Nat.succ := by simp
    rw [count,shape,card_insert_of_notMem zero,card_image_of_injective _ Nat.succ_injective]

end FerlandHoles
