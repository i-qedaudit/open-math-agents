import CrosswordUpper

/-! Necessary conditions on the middle rows and the outer columns of every maximizing grid. -/
namespace CrosswordEquality
open Finset CrosswordLines CrosswordCapacity CrosswordGrid CrosswordUpper

theorem equality_budget {m : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g)
    (best : clues (5*m) g + 6*m = 10*m*m + 8) :
    (maximalIn m g (middle m)).card = spent m (transpose g) (outer m) + 4 ∧
    (maximalIn m g (middle m)).card + spent m g (middle m) = 3*m := by
  have trans : fourGrid (5*m) (transpose g) := ⟨four.2, four.1⟩
  have a := charged hm four
  have b := charged hm trans
  change _ ≤ spent m g (outer m) + 4 at b
  have x := missing four.1
  have y := missing four.2
  have h := partition_cost m g four.1
  have v := partition_cost m (transpose g) four.2
  rw [clues, show 10*m*m = 2*(5*m*m) by ring] at best
  omega

theorem middle_profile {m : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g)
    (best : clues (5*m) g + 6*m = 10*m*m + 8) :
    (maximalIn m g (middle m)).card = 2*m+2 ∧
    (maximalIn m g (trimmed m)).card = 2*m ∧
    spent m (transpose g) (outer m) = 2*(m-1) ∧ spent m g (middle m) = m-2 := by
  let x := (maximalIn m g (middle m)).card
  let y := (maximalIn m g (trimmed m)).card
  have loss : x ≤ y+2 := trim_loss m g hm
  have small : x ≤ 3*m := (card_le_card (filter_subset ..)).trans_eq (middle_card m)
  obtain ⟨charge, all⟩ := equality_budget hm four best
  change x = _ at charge
  change x + _ = _ at all
  change x = _ ∧ y = _ ∧ _
  by_cases z : y=0
  · omega
  by_cases a : y ≤ m
  · have := pair_charge hm four 0 (by change m*0 < y; omega)
    omega
  by_cases b : y ≤ 2*m
  · have := pair_charge hm four 1 (by change m*1 < y; omega)
    omega
  · have := pair_charge hm four 2 (by change m*2 < y; omega)
    omega

theorem middle_deficit {m i : ℕ} {g : Board} (hm : 2 ≤ m) (four : fourGrid (5*m) g)
    (best : clues (5*m) g + 6*m = 10*m*m + 8) (hi : i ∈ middle m) :
    deficit m (g i) ≤ 1 := by
  let mid := middle m
  let isMax (r : ℕ) := count (5*m) (g r) = m
  let missed (r : ℕ) := if ¬isMax r then 1 else 0
  have one (r : ℕ) (hr : r ∈ mid) : missed r ≤ deficit m (g r) := by
    have atMost := count_le (four.1 r (mem_range.mp (mem_filter.mp hr).1))
    dsimp [missed, isMax, deficit]
    split <;> omega
  by_contra! bad
  have strict := sum_lt_sum one (show ∃ r ∈ mid, missed r < deficit m (g r)
    from ⟨i,hi, by dsimp [missed]; split <;> omega⟩)
  have nonmax : (∑ r ∈ mid, missed r) = (mid.filter (fun r => ¬isMax r)).card :=
    (card_filter _ _).symm
  rw [nonmax] at strict
  have total := Finset.card_filter_add_card_filter_not (s := mid) isMax
  change _ + _ = (middle m).card at total
  rw [middle_card] at total
  have exactness := (equality_budget hm four best).2
  change (mid.filter isMax).card + _ = _ at exactness
  change _ < spent m g (middle m) at strict
  omega

theorem pair_profile {m j : ℕ} {g : Board} (hm : 3 ≤ m) (four : fourGrid (5*m) g)
    (best : clues (5*m) g + 6*m = 10*m*m + 8) (hj : j < m-1) :
    deficit m (transpose g (5*j+4)) = 1 ∧ deficit m (transpose g (5*j+5)) = 1 := by
  let d (i : ℕ) := deficit m (transpose g i)
  have base : 2 ≤ m := by omega
  obtain ⟨_, y, total, _⟩ := middle_profile base four best
  have two (t : ℕ) (ht : t < m-1) : 2 ≤ d (5*t+4) + d (5*t+5) := by
    by_contra! small
    have c := pair_capacity base four ht
    rw [y] at c
    have budget := Nat.mul_le_mul_left m (show d (5*t+4) + d (5*t+5) ≤ 1 by omega)
    change _ ≤ m*(d (5*t+4) + d (5*t+5)) at c
    omega
  have exactPair : d (5*j+4) + d (5*j+5) = 2 := by
    have lo := two j hj
    by_contra ne
    have strict := sum_lt_sum (s := range (m-1)) (f := fun _ => 2)
      (fun t ht => two t (mem_range.mp ht)) ⟨j,mem_range.mpr hj,by omega⟩
    have upto := pair_sum m d
    change _ ≤ spent m (transpose g) (outer m) at upto
    simp only [sum_const, card_range, nsmul_eq_mul] at strict
    have impossible : 2*(m-1) < 2*(m-1) := calc
      _ = (m-1)*2 := Nat.mul_comm _ _
      _ < _ := strict
      _ ≤ _ := upto
      _ = _ := total
    exact (Nat.lt_irrefl _) impossible
  let a := 5*j+4
  let b := 5*j+5
  have la := black_capacity base (four.2 a (by dsimp [a]; omega))
  have lb := black_capacity base (four.2 b (by dsimp [b]; omega))
  have ua := black_allowance base (four.2 a (by dsimp [a]; omega))
  have ub := black_allowance base (four.2 b (by dsimp [b]; omega))
  have covered := pair_cover four.1 hj
  rw [y] at covered
  change _ ≤ m*d a at la
  change _ ≤ m*d b at lb
  change _ ≤ m+2*d a at ua
  change _ ≤ m+2*d b at ub
  change 2*m ≤ (blacks m (transpose g a)).card + (blacks m (transpose g b)).card at covered
  change d a + d b = 2 at exactPair
  change d a = 1 ∧ d b = 1
  by_cases zero : d a = 0
  · rw [zero, Nat.mul_zero] at la
    omega
  by_cases zero : d b = 0
  · rw [zero, Nat.mul_zero] at lb
    omega
  omega

theorem outer_profile {m i : ℕ} {g : Board} (hm : 3 ≤ m) (four : fourGrid (5*m) g)
    (best : clues (5*m) g + 6*m = 10*m*m + 8) (hi : i ∈ outer m) :
    deficit m (transpose g i) = if i=0 ∨ i=5*m-1 then 0 else 1 := by
  let d (c : ℕ) := deficit m (transpose g c)
  have hn := mem_range.mp (mem_sdiff.mp hi).1
  by_cases endpoint : i=0 ∨ i=5*m-1
  · rw [if_pos endpoint]
    change d i = 0
    by_contra ne
    let drop (c : ℕ) := if c=i then 0 else d c
    have pairs (j : ℕ) (hj : j < m-1) : 2 ≤ drop (5*j+4) + drop (5*j+5) := by
      obtain ⟨a,b⟩ := pair_profile hm four best hj
      change d _ = 1 at a b
      simp [drop, show 5*j+4 ≠ i by omega, show 5*j+5 ≠ i by omega, a, b]
    have lower := disjoint_pairs drop pairs
    have strict := sum_lt_sum (s := outer m) (f := drop) (g := d)
      (fun c _ => by dsimp [drop]; split <;> omega) ⟨i,hi,by simpa [drop] using Nat.pos_of_ne_zero ne⟩
    change _ < spent m (transpose g) (outer m) at strict
    have total := (middle_profile (by omega : 2 ≤ m) four best).2.2.1
    omega
  · rw [if_neg endpoint]
    have notMiddle := (mem_sdiff.mp hi).2
    have rem : i%5=4 ∨ i%5=0 := by
      by_contra! bad
      exact notMiddle (mem_filter.mpr ⟨mem_range.mpr hn, by omega, by omega⟩)
    rcases rem with fourMod | zeroMod
    · have value := (pair_profile hm four best (j := i/5) (by omega)).1
      rwa [show 5*(i/5)+4=i by omega] at value
    · have value := (pair_profile hm four best (j := i/5-1) (by omega)).2
      rwa [show 5*(i/5-1)+5=i by omega] at value

theorem maximal_columns {m : ℕ} {g : Board} (hm : 3 ≤ m) (four : fourGrid (5*m) g)
    (best : clues (5*m) g + 6*m = 10*m*m + 8) :
    (maximalIn m (transpose g) (range (5*m))).card = 2*m+4 := by
  have borderEnds : maximalIn m (transpose g) (outer m) = {0,5*m-1} := by
    ext i
    simp only [maximalIn, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, maximal⟩
      by_contra neither
      have p := outer_profile hm four best hi
      rw [if_neg neither, deficit, maximal, Nat.sub_self] at p
      omega
    · intro endpt
      have atEdge : i ∈ outer m := by
        simp only [outer, middle, mem_sdiff, mem_filter, mem_range, not_and]
        rcases endpt with rfl | rfl <;> omega
      have d := outer_profile hm four best atEdge
      rw [if_pos endpt, deficit] at d
      have le := count_le (four.2 i (mem_range.mp (mem_sdiff.mp atEdge).1))
      exact ⟨atEdge, by omega⟩
  have splitSet : maximalIn m (transpose g) (range (5*m)) =
      maximalIn m (transpose g) (middle m) ∪ maximalIn m (transpose g) (outer m) := by
    ext i
    simp only [maximalIn, mem_union, mem_filter, outer, mem_sdiff]
    have sub : i ∈ middle m → i ∈ range (5*m) := fun h => (mem_filter.mp h).1
    tauto
  have apart : Disjoint (maximalIn m (transpose g) (middle m))
      (maximalIn m (transpose g) (outer m)) := by
    apply disjoint_left.mpr
    intro i l r
    exact (mem_sdiff.mp (mem_filter.mp r).1).2 (mem_filter.mp l).1
  have trans : fourGrid (5*m) (transpose g) := ⟨four.2, four.1⟩
  have optimum : clues (5*m) (transpose g) + 6*m = 10*m*m+8 := by
    change rowTotal (5*m) (transpose g) + rowTotal (5*m) g + 6*m = _
    rw [Nat.add_comm (rowTotal (5*m) (transpose g))]
    exact best
  have mid := (middle_profile (by omega : 2 ≤ m) trans optimum).1
  rw [splitSet, card_union_of_disjoint apart, mid, borderEnds, card_pair (by omega)]

end CrosswordEquality
