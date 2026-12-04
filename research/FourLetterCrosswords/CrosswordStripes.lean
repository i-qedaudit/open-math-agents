import CrosswordGrid

/-! A phase pattern on a shorter line, with each endpoint repeated four times. -/
namespace CrosswordStripes
open Finset CrosswordLines CrosswordGrid

def limit (k : ℕ) := 5*k+3

def side (k : ℕ) := 5*k+10

def clip (k i : ℕ) := min (i-3) (limit k)

def stripe (k b : ℕ) : Line := fun i => decide (clip k i % 5 ≠ b)

theorem left_clip {k i : ℕ} (h : i ≤ 3) : clip k i = 0 := by
  unfold clip
  omega

theorem center_clip (k h : ℕ) (hb : h ≤ limit k) : clip k (3+h) = h := by
  unfold clip
  omega

theorem right_clip {k i : ℕ} (h : 3 + limit k ≤ i) : clip k i = limit k := by
  unfold clip
  omega

theorem reflected_clip {k i : ℕ} (hi : i < side k) :
    clip k (side k - 1 - i) = limit k - clip k i := by
  unfold side at hi ⊢
  unfold clip limit
  omega

theorem start_iff (k b s : ℕ) : s ∈ starts (side k) (stripe k b) ↔
    (s = 0 ∧ b ≠ 0) ∨ ∃ h < limit k, h % 5 = b ∧ s = 4+h := by
  rw [mem_starts]
  simp only [stripe, decide_eq_true_eq, decide_eq_false_iff_not, not_not]
  constructor
  · rintro ⟨_, white, first | black⟩
    · subst s
      exact Or.inl ⟨rfl, by simpa [clip] using Ne.symm white⟩
    · by_cases zero : s = 0
      · subst s
        exact Or.inl ⟨rfl, by simpa [clip] using Ne.symm white⟩
      have move : clip k s ≠ clip k (s-1) := fun e => white (e ▸ black)
      unfold clip at move black
      refine Or.inr ⟨s-4, by omega, ?_, by omega⟩
      rwa [show min (s-1-3) (limit k) = s-4 by omega] at black
  · rintro (⟨rfl,ne⟩ | ⟨h,hb,eq,rfl⟩)
    · simp [side, clip, Ne.symm ne]
    · have before : clip k (4+h-1) = h := by unfold clip; omega
      have after : clip k (4+h) = h+1 := by unfold clip; omega
      refine ⟨by unfold side limit at *; omega, ?_, Or.inr (by rw [before]; exact eq)⟩
      rw [after]
      omega

theorem stripe_four (k b : ℕ) : Four (side k) (stripe k b) := by
  intro s hs
  rcases (start_iff k b s).mp hs with ⟨rfl,ne⟩ | ⟨h,hb,eq,rfl⟩
  · refine ⟨by unfold side; omega, ?_⟩
    intro i _ hi
    simp [stripe, left_clip (show i ≤ 3 by omega), Ne.symm ne]
  · refine ⟨by unfold side limit at *; omega, ?_⟩
    intro i lo up
    simp only [stripe, decide_eq_true_eq]
    have low : h+1 ≤ clip k i := by unfold clip; omega
    have high : clip k i ≤ h+4 := by unfold clip; omega
    omega

theorem transition_count (k b : ℕ) (hb : b < 5) :
    ((range (limit k)).filter fun i => i % 5 = b).card =
      k + (if b < 3 then 1 else 0) := by
  let f (r : ℕ) := if r=b then 1 else 0
  have block : (∑ i ∈ range 5, f (i%5)) = 1 := by dsimp [f]; interval_cases b <;> decide
  have rest : (∑ i ∈ range 3, f (i%5)) = (if b < 3 then 1 else 0) := by dsimp [f]; interval_cases b <;> decide
  have e := CrosswordLines.periodic_sum f k 3
  rw [block, rest, Nat.mul_one] at e
  simpa only [limit, card_filter, f] using e

theorem stripe_count (k b : ℕ) (hb : b < 5) :
    count (side k) (stripe k b) = if b=1 ∨ b=2 then k+2 else k+1 := by
  let indices := (range (limit k)).filter (fun i => i%5=b)
  let ts := indices.image (fun h => 4+h)
  have mem (s : ℕ) : s ∈ ts ↔ ∃ h < limit k, h%5=b ∧ s=4+h := by
    simp only [ts, indices, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨h, ⟨lo,eq⟩, rfl⟩; exact ⟨h,lo,eq,rfl⟩
    · rintro ⟨h,lo,eq,rfl⟩; exact ⟨h,⟨lo,eq⟩,rfl⟩
  have zero : 0 ∉ ts := by rw [mem]; omega
  have total : ts.card = k + (if b < 3 then 1 else 0) :=
    (card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)).trans (transition_count k b hb)
  by_cases b0 : b=0
  · have shape : starts (side k) (stripe k b) = ts := by
      ext s
      simp [start_iff, mem, b0]
    rw [count, shape, total]
    simp [b0]
  · have shape : starts (side k) (stripe k b) = insert 0 ts := by
      ext s
      simp [start_iff, mem, b0]
    rw [count, shape, card_insert_of_notMem zero, total]
    split_ifs <;> omega

theorem clip_sum (k : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (side k), f (clip k i % 5)) =
      3*f 0 + (k*(∑ i ∈ range 5, f (i%5)) + ∑ i ∈ range 4, f (i%5)) + 3*f 3 := by
  let n := limit k + 1
  have dims : side k = (3+n)+3 := by dsimp [side, n, limit]; omega
  have left : (∑ i ∈ range 3, f (clip k i % 5)) = 3*f 0 := by
    apply Eq.trans (sum_congr rfl fun i hi => ?_) (show (∑ _i ∈ range 3, f 0) = _ by simp)
    rw [left_clip (k := k) (show i ≤ 3 from (mem_range.mp hi).le)]
  have center : (∑ i ∈ range n, f (clip k (3+i) % 5)) = ∑ i ∈ range n, f (i%5) := by
    apply sum_congr rfl
    intro i hi
    rw [center_clip k i (by have := mem_range.mp hi; dsimp [n] at this; omega)]
  have right : (∑ i ∈ range 3, f (clip k (3+n+i) % 5)) = 3*f 3 := by
    apply Eq.trans (sum_congr rfl fun i _ => ?_) (show (∑ _i ∈ range 3, f 3) = _ by simp)
    rw [right_clip (k := k) (by dsimp [n]; omega), show limit k % 5 = 3 by unfold limit; omega]
  rw [dims, sum_range_add, sum_range_add, left, center, right]
  have len : n = 5*k+4 := rfl
  rw [len, CrosswordLines.periodic_sum]

end CrosswordStripes
