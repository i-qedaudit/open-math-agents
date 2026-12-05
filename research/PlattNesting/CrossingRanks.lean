import ExtremalChildren
import BlockDilation

/-! Classification of all strict inversions with their four endpoint labels. -/

namespace NestedPlatt
open Function

def Inversion (a : ℕ → ℕ) (i j : ℕ) : Prop := i < j ∧ a j < a i
def branchIndex (d t : ℕ) := (lower d)^[d] t
def childIndex (d t : ℕ) := (lower d)^[d + 1] t

theorem childIndex_eq (d t : ℕ) : childIndex d t = lower d (branchIndex d t) :=
  iterate_succ_apply' _ _ _

theorem childIndex_strict (d : ℕ) : StrictMono (childIndex d) := (lower_strict d).iterate _

@[simp] theorem branchIndex_one (d : ℕ) : branchIndex d 1 = 1 := lower_iter_one _ _
@[simp] theorem childIndex_one (d : ℕ) : childIndex d 1 = 1 := lower_iter_one _ _

theorem rank_branches (d : ℕ) {t : ℕ} (ht : 0 < t) : slope d d (branchIndex d t) = 1 :=
  (slope_rank d d (lower_iter_pos d d ht)).2 ⟨t, ht, rfl⟩

theorem earlier_block {k q p r h : ℕ} (hr : r < k) (hp : q < p) :
    k * q + r < k * p + h := by
  calc
    k * q + r < k * q + k := by omega
    _ = k * (q + 1) := by ring
    _ ≤ k * p := Nat.mul_le_mul_left k hp
    _ ≤ _ := by omega

theorem block_order {k q p r h : ℕ} (hr : r < k) (hh : h < k) :
    k * q + r < k * p + h ↔ q < p ∨ q = p ∧ r < h := by
  constructor
  · intro hij
    by_cases hq : q < p
    · exact Or.inl hq
    · have hn : ¬p < q := fun hp => (earlier_block hh hp).not_gt hij
      have he : q = p := by omega
      subst p
      exact Or.inr ⟨rfl, by omega⟩
  · rintro (hp | ⟨rfl, hp⟩)
    · exact earlier_block hr hp
    · omega

theorem block_unique {k q p r h : ℕ} (hr : r < k) (hh : h < k)
    (he : k * q + r = k * p + h) : q = p ∧ r = h := by
  have h1 := congrArg (fun n : ℕ => n / k) he
  have h2 := congrArg (fun n : ℕ => n % k) he
  exact ⟨by simpa only [block_quot hr, block_quot hh] using h1,
    by simpa only [block_rem hr, block_rem hh] using h2⟩

theorem inversions_in_blocks (d : ℕ) {k q p r h : ℕ} (hr : r < k) (hh : h < k) :
    Inversion (seq d k) (k * q + r) (k * p + h) ↔
      ∃ t, 0 < t ∧ q = childIndex d t ∧ p = childIndex d t + 1 ∧ 0 < r := by
  have off (u v : ℕ) : u * delta d v ≤ u := by simpa using Nat.mul_le_mul_left u (delta_le d v)
  rw [Inversion, sequence_block d hh, sequence_block d hr, block_order hr hh,
    block_order ((off h p).trans_lt hh) ((off r q).trans_lt hr)]
  constructor
  · rintro ⟨hchild, hparents⟩
    have hqp : q ≤ p := by rcases hchild with hq | ⟨hq, _⟩ <;> omega
    have hG := F_mono d hqp
    have hf : F d p = F d q ∧ h * delta d p < r * delta d q := by
      rcases hparents with hlt | both
      · omega
      · exact both
    have hl : q < p := by
      rcases hchild with hq | ⟨he, ho⟩
      · exact hq
      · subst p
        have := Nat.mul_le_mul_right (delta d q) ho.le
        omega
    have hq := (fiber d q (F d q)).1 rfl
    have hp := (fiber d p (F d q)).1 hf.1
    have hm : 0 < F d q := by
      by_contra! hn
      have h0 : F d q = 0 := by omega
      simp [h0] at hp
      omega
    have hg := lower_gap d hm
    have hs := slope_le d d (F d q)
    have he : slope d d (F d q) = 1 := by omega
    obtain ⟨t, ht, hmt⟩ := (slope_rank d d hm).1 he
    have hi : childIndex d t = lower d (F d q) := by rw [childIndex_eq, branchIndex, ← hmt]
    refine ⟨t, ht, by omega, by omega, ?_⟩
    by_contra! hn
    simp [show r = 0 by omega] at hf
  · rintro ⟨t, ht, rfl, rfl, hrp⟩
    have hm : 0 < branchIndex d t := lower_iter_pos d d ht
    obtain ⟨hg, hs⟩ := flat_child hm (rank_branches d ht)
    rw [childIndex_eq]
    refine ⟨Or.inl (by omega), Or.inr ⟨?_, ?_⟩⟩
    · rw [hg, F_lower]
    · simpa [hs, delta_lower d hm] using hrp

theorem all_inversions (d : ℕ) {k : ℕ} (hk : 0 < k) (i j : ℕ) :
    Inversion (seq d k) i j ↔ ∃ t r h, 0 < t ∧ 0 < r ∧ r < k ∧ h < k ∧
      i = k * childIndex d t + r ∧ j = k * (childIndex d t + 1) + h := by
  constructor
  · intro hc
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ i = k * q + r :=
      ⟨i / k, i % k, Nat.mod_lt _ hk, (Nat.div_add_mod i k).symm⟩
    obtain ⟨p, h, hh, rfl⟩ : ∃ p h, h < k ∧ j = k * p + h :=
      ⟨j / k, j % k, Nat.mod_lt _ hk, (Nat.div_add_mod j k).symm⟩
    obtain ⟨t, ht, rfl, rfl, hrp⟩ := (inversions_in_blocks d hr hh).1 hc
    exact ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
  · rintro ⟨t, r, h, ht, hrp, hr, hh, rfl, rfl⟩
    exact (inversions_in_blocks d hr hh).2 ⟨t, ht, rfl, rfl, hrp⟩

theorem inversion_parents (d : ℕ) {k t r h : ℕ} (ht : 0 < t) (hr : r < k) (hh : h < k) :
    seq d k (k * childIndex d t + r) = k * branchIndex d t + r ∧
    seq d k (k * (childIndex d t + 1) + h) = k * branchIndex d t := by
  have hm : 0 < branchIndex d t := lower_iter_pos d d ht
  obtain ⟨hg, hs⟩ := flat_child hm (rank_branches d ht)
  rw [childIndex_eq, sequence_block d hr, sequence_block d hh, F_lower, delta_lower d hm, hg, hs]
  simp

theorem rising_and_flat_disjoint (d : ℕ) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    childIndex d t ≠ childIndex d s + 1 := by
  intro he
  have hp := delta_lower d (lower_iter_pos d d ht)
  have hf := (flat_child (lower_iter_pos d d hs) (rank_branches d hs)).2
  change delta d (lower d (branchIndex d t)) = 1 at hp
  change delta d (lower d (branchIndex d s) + 1) = 0 at hf
  rw [← childIndex_eq, he, childIndex_eq] at hp
  omega

end NestedPlatt
