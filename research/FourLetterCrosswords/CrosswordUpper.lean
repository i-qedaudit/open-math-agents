import CrosswordCapacity
import CrosswordGrid

/-! The upper bound at every multiple of five holds even without symmetry and connectivity. -/
namespace CrosswordUpper
open Finset CrosswordLines CrosswordGrid CrosswordCapacity

def maximalIn (m : ℕ) (g : Board) (indices : Finset ℕ) : Finset ℕ :=
  indices.filter fun i => count (5*m) (g i) = m

def spent (m : ℕ) (g : Board) (indices : Finset ℕ) : ℕ :=
  ∑ i ∈ indices, deficit m (g i)

theorem trim_loss (m : ℕ) (g : Board) (hm : 2 ≤ m) :
    (maximalIn m g (middle m)).card ≤ (maximalIn m g (trimmed m)).card + 2 := by
  have sub : maximalIn m g (middle m) ⊆ maximalIn m g (trimmed m) ∪ ends m := by
    intro i hi
    obtain ⟨mem, full⟩ := mem_filter.mp hi
    by_cases edge : i ∈ ends m
    · exact mem_union_right _ edge
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem, edge⟩, full⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans_eq (by rw [ends_card hm]))

theorem pair_cover {m : ℕ} {g : Board} (four : fourRows (5*m) g) {j : ℕ} (hj : j < m-1) :
    (maximalIn m g (trimmed m)).card ≤ (blacks m (transpose g (5*j+4))).card +
      (blacks m (transpose g (5*j+5))).card := by
  let a := 5*j+4
  let b := 5*j+5
  have sub : maximalIn m g (trimmed m) ⊆ blacks m (transpose g a) ∪ blacks m (transpose g b) := by
    intro i hi
    obtain ⟨mem, maximal⟩ := mem_filter.mp hi
    have hin := (mem_trim.mp mem).1
    rcases maximal_gap (four i hin) maximal hj with left | right
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, left⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem, right⟩)
  exact (card_le_card sub).trans (card_union_le ..)

theorem pair_capacity {m : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g)
    {j : ℕ} (hj : j < m-1) :
    (maximalIn m g (trimmed m)).card ≤ m * (deficit m (transpose g (5*j+4)) +
      deficit m (transpose g (5*j+5))) := by
  have la := black_capacity hm (four.2 (5*j+4) (by omega))
  have lb := black_capacity hm (four.2 (5*j+5) (by omega))
  rw [Nat.mul_add]
  exact (pair_cover four.1 hj).trans (Nat.add_le_add la lb)

theorem pair_sum (m : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (m-1), (f (5*j+4) + f (5*j+5))) ≤ ∑ c ∈ outer m, f c := by
  let pair (j : ℕ) : Finset ℕ := {5*j+4, 5*j+5}
  have sep : (↑(range (m-1)) : Set ℕ).PairwiseDisjoint pair := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ia ja
    simp only [pair, mem_insert, mem_singleton] at ia ja
    omega
  have sub : (range (m-1)).biUnion pair ⊆ outer m := by
    intro a ha
    obtain ⟨j, hj, p⟩ := mem_biUnion.mp ha
    have hj := mem_range.mp hj
    simp only [pair, mem_insert, mem_singleton] at p
    simp only [outer, middle, mem_sdiff, mem_filter, mem_range, not_and]
    rcases p with rfl | rfl <;> omega
  have le := sum_le_sum_of_subset (f := f) sub
  rw [sum_biUnion sep] at le
  simpa [pair, show ∀ j : ℕ, 5*j+4 ≠ 5*j+5 by omega] using le

theorem disjoint_pairs {m : ℕ} (f : ℕ → ℕ) {k : ℕ}
    (each : ∀ j < m-1, k ≤ f (5*j+4) + f (5*j+5)) :
    (m-1)*k ≤ ∑ c ∈ outer m, f c := by
  have lo := sum_le_sum (s := range (m-1)) (f := fun _ => k)
    (fun j hj => each j (mem_range.mp hj))
  exact (by simpa using lo : (m-1)*k ≤ _).trans (pair_sum m f)

theorem pair_charge {m : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g) (k : ℕ)
    (more : m*k < (maximalIn m g (trimmed m)).card) :
    (m-1)*(k+1) ≤ spent m (transpose g) (outer m) := by
  apply disjoint_pairs
  intro j hj
  by_contra! bad
  have bound := Nat.mul_le_mul_left m (show deficit m (transpose g (5*j+4)) +
      deficit m (transpose g (5*j+5)) ≤ k by omega)
  exact (not_le_of_gt more) ((pair_capacity hm four hj).trans bound)

theorem charged {m : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g) :
    (maximalIn m g (middle m)).card ≤ spent m (transpose g) (outer m) + 4 := by
  let x := (maximalIn m g (middle m)).card
  let y := (maximalIn m g (trimmed m)).card
  have loss : x ≤ y + 2 := trim_loss m g hm
  have small : x ≤ 3*m := (card_le_card (filter_subset ..)).trans_eq (middle_card m)
  change x ≤ _
  by_cases z : y = 0
  · omega
  by_cases a : y ≤ m
  · have := pair_charge hm four 0 (by omega)
    omega
  by_cases b : y ≤ 2*m
  · have := pair_charge hm four 1 (by omega)
    omega
  · have := pair_charge hm four 2 (by omega)
    omega

theorem missing {m : ℕ} {g : Board} (four : fourRows (5*m) g) :
    3*m ≤ (maximalIn m g (middle m)).card + spent m g (middle m) := by
  let mid := middle m
  let isMax (i : ℕ) := count (5*m) (g i) = m
  have one (i : ℕ) (hi : i ∈ mid) : (if ¬ isMax i then 1 else 0) ≤ deficit m (g i) := by
    have n := mem_range.mp (mem_filter.mp hi).1
    have := count_le (four i n)
    dsimp [isMax, deficit]
    split <;> omega
  have le := sum_le_sum one
  rw [← card_filter] at le
  have all := Finset.card_filter_add_card_filter_not (s := mid) isMax
  change _ + _ = (middle m).card at all
  rw [middle_card] at all
  change 3*m ≤ (mid.filter isMax).card + _
  exact all ▸ Nat.add_le_add_left le _

theorem partition_cost (m : ℕ) (g : Board) (four : fourRows (5*m) g) :
    rowTotal (5*m) g + spent m g (middle m) + spent m g (outer m) = 5*m*m := by
  let f (i : ℕ) := deficit m (g i)
  have pieces := sum_sdiff (f := f) (show middle m ⊆ range (5*m) from filter_subset ..)
  have point (r : ℕ) (hr : r ∈ range (5*m)) : count (5*m) (g r) + f r = m := by
    have := count_le (four r (mem_range.mp hr))
    dsimp [f, deficit]
    omega
  have total := sum_congr rfl point
  rw [sum_add_distrib] at total
  simp only [sum_const, card_range, nsmul_eq_mul] at total
  change spent m g (outer m) + spent m g (middle m) = _ at pieces
  change rowTotal (5*m) g + (∑ r ∈ range (5*m), f r) = 5*m*m at total
  calc
    _ = rowTotal (5*m) g + (spent m g (outer m) + spent m g (middle m)) := by omega
    _ = _ := by rw [pieces]; exact total

theorem upper {m : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g) :
    clues (5*m) g + 6*m ≤ 10*m*m + 8 := by
  have trans : fourGrid (5*m) (transpose g) := ⟨four.2, four.1⟩
  have a := charged hm four
  have b := charged hm trans
  change _ ≤ spent m g (outer m) + 4 at b
  have x := missing four.1
  have y := missing four.2
  have h := partition_cost m g four.1
  have v := partition_cost m (transpose g) four.2
  have sq : 10*m*m = 2*(5*m*m) := by ring
  rw [clues, sq]
  omega

end CrosswordUpper
