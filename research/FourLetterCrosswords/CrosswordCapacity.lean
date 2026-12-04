import CrosswordLines

/-! Two marked white cells in each clue control the black cells at the marked indices. -/
namespace CrosswordCapacity
open Finset CrosswordLines

theorem mem_trim {i m : ℕ} : i ∈ trimmed m ↔
    i < 5 * m ∧ 1 ≤ i % 5 ∧ i % 5 ≤ 3 ∧ i ≠ 1 ∧ i ≠ 5 * m - 2 := by
  simp [trimmed, middle, ends]
  tauto

theorem two_marks {m s : ℕ} (hm : 2 ≤ m) (hs : s + 3 < 5 * m) :
    ∃ u ∈ trimmed m, ∃ v ∈ trimmed m, s ≤ u ∧ u < v ∧ v ≤ s + 3 := by
  let marked (i : ℕ) := i ∈ trimmed m
  have pair : (marked s ∧ marked (s+1)) ∨ (marked s ∧ marked (s+2)) ∨
      (marked s ∧ marked (s+3)) ∨ (marked (s+1) ∧ marked (s+2)) ∨
      (marked (s+1) ∧ marked (s+3)) ∨ (marked (s+2) ∧ marked (s+3)) := by
    simp only [marked, mem_trim]
    omega
  rcases pair with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
    exact ⟨_, a, _, b, by omega, by omega, by omega⟩

def blacks (m : ℕ) (w : Line) : Finset ℕ := (trimmed m).filter fun i => w i = false

theorem white_marks {m : ℕ} {w : Line} (hm : 2 ≤ m) (full : Four (5 * m) w) :
    2 * count (5 * m) w ≤ ((trimmed m).filter fun i => w i = true).card := by
  let ss := starts (5 * m) w
  let marks (i : ℕ) := (trimmed m).filter (fun j => i ≤ j ∧ j ≤ i + 3)
  have enough (i : ℕ) (hi : i ∈ ss) : 2 ≤ (marks i).card := by
    obtain ⟨u, hu, v, hv, lo, lt, up⟩ := two_marks hm (full i hi).1
    have sub : ({u,v} : Finset ℕ) ⊆ marks i := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact mem_filter.mpr ⟨hu, lo, by omega⟩
      · exact mem_filter.mpr ⟨hv, by omega, up⟩
    simpa only [card_pair lt.ne] using card_le_card sub
  have disjoint : (↑ss : Set ℕ).PairwiseDisjoint marks := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro k hk h₂
    obtain ⟨_, lo, up⟩ := mem_filter.mp hk
    obtain ⟨_, lo₂, up₂⟩ := mem_filter.mp h₂
    rcases lt_or_gt_of_ne ne with less | greater
    · have := spaced full hi hj less
      omega
    · have := spaced full hj hi greater
      omega
  have sub : ss.biUnion marks ⊆ (trimmed m).filter (fun i => w i = true) := by
    intro k hk
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hk
    obtain ⟨core, lo, up⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨core, (full i hi).2 k lo up⟩
  have lower := sum_le_sum enough
  rw [← card_biUnion disjoint] at lower
  have total := lower.trans (card_le_card sub)
  simpa [ss, count, Nat.mul_comm] using total

theorem black_allowance {m : ℕ} {w : Line} (hm : 2 ≤ m) (full : Four (5 * m) w) :
    (blacks m w).card + 2 ≤ m + 2 * deficit m w := by
  have total := Finset.card_filter_add_card_filter_not (s := trimmed m) (fun i => w i = true)
  simp only [Bool.not_eq_true] at total
  change _ + (blacks m w).card = _ at total
  have capacity := white_marks hm full
  have size := trimmed_card hm
  have cap := count_le full
  unfold deficit
  omega

theorem black_capacity {m : ℕ} {w : Line} (hm : 2 ≤ m) (full : Four (5 * m) w) :
    (blacks m w).card ≤ m * deficit m w := by
  let c := count (5 * m) w
  by_cases maximal : c = m
  · have none : blacks m w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨t, black⟩ := mem_filter.mp hi
      have white := maximal_middle full maximal (mem_sdiff.mp t).1
      simp [black] at white
    rw [none, card_empty]
    omega
  · have allowance := black_allowance hm full
    have le := count_le full
    let d := deficit m w
    have eq : c + d = m := by dsimp [c, d, deficit]; omega
    have pos : 1 ≤ d := by omega
    have gain := Nat.zero_le ((m - 2) * (d - 1))
    have e : m = (m - 2) + 2 := by omega
    have e' : d = (d - 1) + 1 := by omega
    have big : m + 2 * d ≤ m * d + 2 := by nlinarith only [gain, e, e', congrArg₂ (· * ·) e e']
    change (blacks m w).card ≤ m * d
    change (blacks m w).card + 2 ≤ m + 2*d at allowance
    omega

end CrosswordCapacity
