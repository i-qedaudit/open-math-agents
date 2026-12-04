import RectLines
import RectPeriods

/-! A line of period four expanded to three copies of each endpoint. -/
namespace FerlandPeriodic
open Finset WeakLines RectLines

def clip (d i : ℕ) := min (i-2) d
def extent (d : ℕ) := d+5
def stripe (d z : ℕ) : Line := fun i => decide (clip d i%4 ≠ z)

theorem stripe_start {d z s : ℕ} : s ∈ starts (extent d) (stripe d z) ↔
    (s=0 ∧ z ≠ 0) ∨ ∃ j<d, j%4=z ∧ s=j+3 := by
  rw [mem_starts]
  simp only [stripe,decide_eq_true_eq,decide_eq_false_iff_not,not_not]
  constructor
  · rintro ⟨hs,white,zero|black⟩
    · subst s
      exact Or.inl ⟨rfl,by simpa [clip] using Ne.symm white⟩
    · by_cases zero : s=0
      · subst s; exact Or.inl ⟨rfl,by simpa [clip] using Ne.symm white⟩
      · have step : clip d s ≠ clip d (s-1) := fun eq => white (eq ▸ black)
        unfold clip at step black
        refine Or.inr ⟨s-3,by omega,?_,by omega⟩
        rwa [show min (s-1-2) d=s-3 by omega] at black
  · rintro (⟨rfl,ne⟩|⟨j,hj,phase,rfl⟩)
    · refine ⟨by unfold extent; omega,?_,Or.inl rfl⟩
      simpa [clip] using Ne.symm ne
    · have before : clip d (j+3-1)=j := by unfold clip; omega
      have after : clip d (j+3)=j+1 := by unfold clip; omega
      exact ⟨by unfold extent; omega,by rw [after]; omega,Or.inr (by rw [before,phase])⟩

theorem stripe_minimum (d z : ℕ) : Minimum 3 (extent d) (stripe d z) := by
  intro s mem
  rcases stripe_start.mp mem with ⟨rfl,ne⟩|⟨j,hj,phase,rfl⟩
  · refine ⟨by unfold extent; omega,?_⟩
    intro i _ hi
    simp only [stripe,decide_eq_true_eq]
    unfold clip
    omega
  · refine ⟨by unfold extent; omega,?_⟩
    intro i lo hi
    simp only [stripe,decide_eq_true_eq]
    unfold clip
    omega

theorem stripe_count {z : ℕ} (hz : z<4) (t : ℕ) : count (extent (4*t+1)) (stripe (4*t+1) z)=t+1 := by
  let B := (range (4*t+1)).filter (fun i => i%4=z)
  let A := B.image (fun j => j+3)
  have mem (s : ℕ) : s ∈ A ↔ ∃ j<4*t+1, j%4=z ∧ s=j+3 := by
    simp only [A,B,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨j,⟨hj,eq⟩,rfl⟩; exact ⟨j,hj,eq,rfl⟩
    · rintro ⟨j,hj,eq,rfl⟩; exact ⟨j,⟨hj,eq⟩,rfl⟩
  have zero : 0 ∉ A := by rw [mem]; omega
  have number : A.card=t+(if z<1 then 1 else 0) :=
    (card_image_of_injective B (fun _ _ eq => Nat.add_right_cancel eq)).trans
      (RectPeriods.residue_count (k:=3) hz (by decide : 1 ≤ 3+1) t)
  by_cases z0 : z=0
  · have shape : starts (extent (4*t+1)) (stripe (4*t+1) z)=A := by
      ext s; simp [stripe_start,mem,z0]
    rw [count,shape,number]
    simp [z0]
  · have shape : starts (extent (4*t+1)) (stripe (4*t+1) z)=insert 0 A := by
      ext s; simp [stripe_start,mem,z0]
    rw [count,shape,card_insert_of_notMem zero,number,if_neg (by omega : ¬z<1)]

end FerlandPeriodic
