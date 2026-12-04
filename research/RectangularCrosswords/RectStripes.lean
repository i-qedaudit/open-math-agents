import RectLines

/-! Periodic black cells on a line whose two endpoints are expanded to k copies. -/
namespace RectStripes
open Finset RectResidues RectLines
open WeakLines (Line starts count mem_starts)

def limit (k t : ℕ) := (k+1)*t+2
def clip (k t i : ℕ) := min (i-(k-1)) (limit k t)
def stripe (k t b : ℕ) : Line := fun i => decide (clip k t i%(k+1) ≠ b)

theorem dimension {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    span k (t+1)=(k-1)+(limit k t+1)+(k-1) := by
  rw [span,Nat.mul_succ,limit]
  omega

theorem left_clip {k t i : ℕ} (h : i ≤ k-1) : clip k t i=0 := by unfold clip; omega

theorem middle_clip {k t i : ℕ} (h : i ≤ limit k t) : clip k t (k-1+i)=i := by unfold clip; omega

theorem right_clip {k t i : ℕ} (h : k-1+limit k t ≤ i) : clip k t i=limit k t := by unfold clip; omega

theorem start_iff {k : ℕ} (hk : 2 ≤ k) (t b s : ℕ) :
    s ∈ starts (span k (t+1)) (stripe k t b) ↔
      (s=0 ∧ b ≠ 0) ∨ ∃ j < limit k t, j%(k+1)=b ∧ s=k+j := by
  rw [mem_starts]
  simp only [stripe,decide_eq_true_eq,decide_eq_false_iff_not,not_not]
  have dim := dimension hk t
  constructor
  · rintro ⟨_,white,zero|black⟩
    · subst s
      exact Or.inl ⟨rfl,by simpa [clip] using Ne.symm white⟩
    · by_cases zero : s=0
      · subst s
        exact Or.inl ⟨rfl,by simpa [clip] using Ne.symm white⟩
      have move : clip k t s ≠ clip k t (s-1) := fun e => white (e ▸ black)
      unfold clip at move black
      refine Or.inr ⟨s-k,by omega,?_,by omega⟩
      rwa [show min (s-1-(k-1)) (limit k t)=s-k by omega] at black
  · rintro (⟨rfl,ne⟩|⟨j,jb,phase,rfl⟩)
    · exact ⟨by omega,by simpa [clip] using Ne.symm ne,Or.inl rfl⟩
    · have before : clip k t (k+j-1)=j := by unfold clip; omega
      have after : clip k t (k+j)=j+1 := by unfold clip; omega
      refine ⟨by omega,?_,Or.inr (by rw [before]; exact phase)⟩
      rw [after,←phase]
      intro eq
      have gap := same_separated (k:=k) (show j<j+1 by omega) eq.symm
      omega

theorem stripe_minimum {k : ℕ} (hk : 2 ≤ k) (t b : ℕ) :
    Minimum k (span k (t+1)) (stripe k t b) := by
  intro s hs
  have dim := dimension hk t
  rcases (start_iff hk t b s).mp hs with ⟨rfl,ne⟩|⟨j,jb,phase,rfl⟩
  · refine ⟨by omega,?_⟩
    intro i _ hi
    simp [stripe,left_clip (show i ≤ k-1 by omega),Ne.symm ne]
  · refine ⟨by omega,?_⟩
    intro i lo up
    simp only [stripe,decide_eq_true_eq]
    have lower : j<clip k t i := by unfold clip; omega
    have upper : clip k t i ≤ j+k := by unfold clip; omega
    intro eq
    have gap := same_separated lower (phase.trans eq.symm)
    omega

end RectStripes
