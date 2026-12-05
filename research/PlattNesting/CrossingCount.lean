import CrossingRanks

/-! Count the pairs i < j < n with strictly reversed parent labels. -/

namespace NestedPlatt
open Function Finset
open scoped BigOperators

def completed (d N : ℕ) := (F d)^[d + 1] (N - 2)

@[simp] theorem completed_zero (d : ℕ) : completed d 0 = 0 := by simp [completed]

theorem completed_succ (d N : ℕ) : completed d (N + 1) = N - F d N := by
  cases N with
  | zero => simp [completed]
  | succ N =>
    have h := F_sum d N
    change (F d)^[d + 1] (N + 1 + 1 - 2) = N + 1 - F d (N + 1)
    rw [show N + 1 + 1 - 2 = N by omega]
    omega

theorem completed_mono (d : ℕ) : Monotone (completed d) :=
  fun _ _ h => (F_mono d).iterate _ (Nat.sub_le_sub_right h _)

theorem rank_cutoff (d : ℕ) {t : ℕ} (ht : 0 < t) (N : ℕ) :
    childIndex d t + 1 < N ↔ t ≤ completed d N := by
  rw [completed, ← lower_iter_adjunction]
  change childIndex d t + 1 < N ↔ childIndex d t ≤ N - 2
  have hp : 0 < childIndex d t := lower_iter_pos d (d + 1) ht
  omega

theorem completed_step (d N : ℕ) : completed d (N + 1) - completed d N ≤ 1 := by
  cases N with
  | zero => simp [completed]
  | succ N =>
    rw [completed_succ, completed_succ]
    have h := (F_adjacent d N).1
    omega

theorem new_rank (d N : ℕ) : completed d N < completed d (N + 1) ↔
    ∃ t, 0 < t ∧ N = childIndex d t + 1 := by
  constructor
  · intro h
    let t := completed d (N + 1)
    have ht : 0 < t := by dsimp [t]; omega
    have h1 := (rank_cutoff d ht (N + 1)).2 le_rfl
    have h2 : ¬ childIndex d t + 1 < N := by rw [rank_cutoff d ht]; dsimp [t]; omega
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    have h1 := (rank_cutoff d ht (childIndex d t + 1 + 1)).1 (Nat.lt_succ_self _)
    have h2 : ¬ t ≤ completed d (childIndex d t + 1) := by rw [← rank_cutoff d ht]; omega
    omega

def leftPartners (a : ℕ → ℕ) (j : ℕ) : Finset ℕ := (range j).filter (fun i => a j < a i)

@[simp] theorem mem_leftPartners (a : ℕ → ℕ) (i j : ℕ) :
    i ∈ leftPartners a j ↔ Inversion a i j := by simp [leftPartners, Inversion]

theorem flat_partners (d : ℕ) {k t h : ℕ} (ht : 0 < t) (hh : h < k) :
    leftPartners (seq d k) (k * (childIndex d t + 1) + h) =
      (range (k - 1)).image (fun u => k * childIndex d t + (u + 1)) := by
  ext i
  rw [mem_leftPartners, all_inversions d (by omega), mem_image]
  constructor
  · rintro ⟨s, r, f, _, hrp, hr, hf, hi, hj⟩
    have he := (block_unique hh hf hj).1
    have hq : childIndex d t = childIndex d s := by omega
    refine ⟨r - 1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hrp, hq, hi]
  · rintro ⟨u, hu, rfl⟩
    have := mem_range.mp hu
    exact ⟨t, u + 1, h, ht, by omega, by omega, hh, rfl, rfl⟩

theorem count_ending (d : ℕ) {k N h : ℕ} (hh : h < k) :
    (leftPartners (seq d k) (k * N + h)).card =
      (k - 1) * (completed d (N + 1) - completed d N) := by
  have hle := completed_mono d (show N ≤ N + 1 by omega)
  have hup := completed_step d N
  by_cases hn : completed d N < completed d (N + 1)
  · obtain ⟨t, ht, he⟩ := (new_rank d N).1 hn
    have h1 : completed d (N + 1) - completed d N = 1 := by omega
    rw [h1, Nat.mul_one, he, flat_partners d ht hh, card_image_of_injective, card_range]
    intro x y h
    change k * childIndex d t + (x + 1) = k * childIndex d t + (y + 1) at h
    omega
  · have h0 : completed d (N + 1) - completed d N = 0 := by omega
    rw [h0, Nat.mul_zero, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨t, _, f, ht, _, _, hf, _, he⟩ := (all_inversions d (by omega) i _).1 ((mem_leftPartners _ _ _).1 hi)
    exact hn ((new_rank d N).2 ⟨t, ht, (block_unique hh hf he).1⟩)

def pairCount (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, (leftPartners a j).card

theorem incomplete_block (d : ℕ) {k : ℕ} (N h : ℕ) (hh : h ≤ k) :
    pairCount (seq d k) (k * N + h) = pairCount (seq d k) (k * N) +
      h * ((k - 1) * (completed d (N + 1) - completed d N)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hlt : h < k := by omega
    have hp := ih hlt.le
    rw [Nat.add_succ, pairCount, sum_range_succ, count_ending d hlt]
    change pairCount (seq d k) (k * N + h) + _ = _
    rw [hp, Nat.succ_mul]
    omega

theorem full_blocks (d k N : ℕ) : pairCount (seq d k) (k * N) = k * (k - 1) * completed d N := by
  induction N with
  | zero => simp [pairCount]
  | succ N ih =>
    rw [Nat.mul_succ, incomplete_block d N k le_rfl, ih, ← Nat.mul_assoc, ← Nat.mul_add,
      Nat.add_sub_of_le (completed_mono d (show N ≤ N + 1 by omega))]

theorem prefix_count (d : ℕ) {k N h : ℕ} (hh : h ≤ k) :
    pairCount (seq d k) (k * N + h) = k * (k - 1) * completed d N +
      h * (k - 1) * (completed d (N + 1) - completed d N) := by
  rw [incomplete_block d N h hh, full_blocks, Nat.mul_assoc h]

/-- The ranks visible immediately before child j are determined by a single call to F. -/
theorem shifted_full_count (d k N : ℕ) :
    pairCount (seq d k) (k * (N + 1)) = k * (k - 1) * (N - F d N) := by
  rw [full_blocks, completed_succ]

end NestedPlatt
