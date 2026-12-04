import RectStripes
import RectPeriods

/-! Counts of clue starts and expanded indices in the attaining grid. -/
namespace RectStripeCount
open Finset RectResidues RectStripes RectPeriods
open WeakLines (starts count)

theorem stripe_count {k b : ℕ} (hk : 2 ≤ k) (hb : b<k+1) (t : ℕ) :
    count (span k (t+1)) (stripe k t b) = (t+1)+(if b=1 then 1 else 0) := by
  let B := (range (limit k t)).filter (fun i => i%(k+1)=b)
  let A := B.image (fun j => k+j)
  have mem (s : ℕ) : s ∈ A ↔ ∃ j<limit k t, j%(k+1)=b ∧ s=k+j := by
    simp only [A,B,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨j,⟨jb,eq⟩,rfl⟩; exact ⟨j,jb,eq,rfl⟩
    · rintro ⟨j,jb,eq,rfl⟩; exact ⟨j,⟨jb,eq⟩,rfl⟩
  have zero : 0 ∉ A := by rw [mem]; omega
  have number : A.card=t+(if b<2 then 1 else 0) :=
    (card_image_of_injective B (fun _ _ eq => Nat.add_left_cancel eq)).trans
      (residue_count hb (by omega : 2 ≤ k+1) t)
  by_cases b0 : b=0
  · have shape : starts (span k (t+1)) (stripe k t b)=A := by
      ext s
      simp [start_iff hk,mem,b0]
    rw [count,shape,number]
    simp [b0]
  · have shape : starts (span k (t+1)) (stripe k t b)=insert 0 A := by
      ext s
      simp [start_iff hk,mem,b0]
    rw [count,shape,card_insert_of_notMem zero,number]
    split_ifs <;> omega

theorem clip_sum {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (span k (t+1)), f (clip k t i%(k+1))) =
      (k-1)*f 0 + (∑ i ∈ range (limit k t+1), f (i%(k+1))) + (k-1)*f 2 := by
  let L := limit k t+1
  have left : (∑ i ∈ range (k-1), f (clip k t i%(k+1)))=(k-1)*f 0 := by
    apply Eq.trans (sum_congr rfl fun i hi => ?_) (show (∑ _i ∈ range (k-1), f 0)=_ by simp)
    rw [left_clip (k:=k) (show i ≤ k-1 from (mem_range.mp hi).le),Nat.zero_mod]
  have center : (∑ i ∈ range L, f (clip k t (k-1+i)%(k+1)))=∑ i ∈ range L, f (i%(k+1)) := by
    apply sum_congr rfl
    intro i hi
    rw [middle_clip (by have := mem_range.mp hi; dsimp [L] at this; omega)]
  have phase : limit k t%(k+1)=2 := block_residue k t hk
  have right : (∑ i ∈ range (k-1), f (clip k t (k-1+L+i)%(k+1)))=(k-1)*f 2 := by
    apply Eq.trans (sum_congr rfl fun i _ => ?_) (show (∑ _i ∈ range (k-1), f 2)=_ by simp)
    rw [right_clip (by dsimp [L]; omega),phase]
  rw [dimension hk t,sum_range_add,sum_range_add,left,center,right]

theorem zero_indices {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    ((range (span k (t+1))).filter fun i => clip k t i%(k+1)=0).card=t+k := by
  let f (z : ℕ) := if z=0 then 1 else 0
  have middle := residue_count (b:=0) (by omega : 0<k+1) (by omega : 3 ≤ k+1) t
  have len : limit k t+1=(k+1)*t+3 := by unfold limit; omega
  have cnt : (∑ i ∈ range (limit k t+1), f (i%(k+1)))=t+1 := by
    rw [len]
    rw [if_pos (by decide : 0<3),card_filter] at middle
    exact middle
  have h := clip_sum hk t f
  rw [cnt] at h
  have f0 : f 0=1 := rfl
  have f2 : f 2=0 := rfl
  rw [f0,f2,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at h
  rw [card_filter]
  change (∑ i ∈ range (span k (t+1)), f (clip k t i%(k+1)))=t+k
  omega

end RectStripeCount
