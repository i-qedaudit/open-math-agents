import SkylineCheck

namespace SkylineBlocks

open OMA.S_oeis_a401614

def upperLevels {n : ℕ} (h : Fin n → ℕ) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => k ≤ h i

private def before {n : ℕ} (h : Fin n → ℕ) (k : ℕ) (i : Fin n) : Finset (Fin n) :=
  (upperLevels h (k+1)).filter fun j => j < i

private theorem same_gap_sees {n : ℕ} {h : Fin n → ℕ} {k : ℕ} {i j : Fin n}
    (hi : h i = k) (hj : h j = k) (hij : i < j)
    (he : (before h k i).card = (before h k j).card) : Sees h i j := by
  apply above_middle hij
  intro p hl hr
  have sub : before h k i ⊆ before h k j := by
    intro a ha
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm,ha.trans hij⟩
  have eqn := Finset.eq_of_subset_of_card_le sub he.ge
  suffices hp : h p ≤ k by simpa [hi,hj] using hp
  by_contra! ha
  have large : p ∈ upperLevels h (k+1) := by simpa [upperLevels] using ha
  have mem : p ∈ before h k j := Finset.mem_filter.mpr ⟨large,hr⟩
  rw [← eqn] at mem
  exact (not_lt_of_ge hl.le) (Finset.mem_filter.mp mem).2

/-- At any fixed level, each gap between strictly taller roofs contains at most k+1 roofs of height k. -/
theorem level_count {n : ℕ} (h : Fin n → ℕ)
    (weak : ∀ i, degree h i ≤ h i) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin n => h i = k)).card ≤
      (k+1)*((upperLevels h (k+1)).card+1) := by
  let layer := Finset.univ.filter (fun i : Fin n => h i = k)
  let room (i : Fin n) := (before h k i).card
  let rooms := Finset.range ((upperLevels h (k+1)).card+1)
  have maps (a : Fin n) (_ : a ∈ layer) : room a ∈ rooms := by
    have hsub : before h k a ⊆ upperLevels h (k+1) := Finset.filter_subset _ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hsub))
  have bound (r : ℕ) (_ : r ∈ rooms) :
      (layer.filter fun a => room a = r).card ≤ k+1 := by
    let s := layer.filter fun a => room a = r
    change s.card ≤ k+1
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi⟩ := hn
      have info (j : Fin n) (hj : j ∈ s) : h j = k ∧ room j = r := by
        simpa [s,layer] using hj
      obtain ⟨ih,ir⟩ := info i hi
      have sub : s.erase i ⊆ Finset.univ.filter (fun j => edge h i j = true) := by
        intro j hj
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
        obtain ⟨jh,jr⟩ := info j hm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, (edge_iff _ _ _).mpr ?_⟩
        rcases lt_or_gt_of_ne hne with hjl | hjr
        · exact (sees_comm h j i).mp (same_gap_sees jh ih hjl (jr.trans ir.symm))
        · exact same_gap_sees ih jh hjr (ir.trans jr.symm)
      have a : (s.erase i).card ≤ degree h i := Finset.card_le_card sub
      have b := weak i
      have c := Finset.card_erase_add_one hi
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have count := Finset.card_le_mul_card_image_of_maps_to maps (k+1) bound
  simpa [rooms,layer] using count

theorem tail_step {n : ℕ} (h : Fin n → ℕ) (weak : ∀ i, degree h i ≤ h i) (k : ℕ) :
    (upperLevels h k).card+1 ≤ (k+2)*((upperLevels h (k+1)).card+1) := by
  let s := upperLevels h k
  have low : s.filter (fun i => h i = k) = Finset.univ.filter (fun i => h i = k) := by
    ext i
    simp only [s,upperLevels,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have high : s.filter (fun i => ¬ h i = k) = upperLevels h (k+1) := by
    ext i
    simp only [s,upperLevels,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  have split := Finset.card_filter_add_card_filter_not (s := s) (fun i => h i = k)
  rw [low,high] at split
  have hcount := level_count h weak k
  change s.card+1 ≤ _
  rw [show k+2 = (k+1)+1 by omega, Nat.add_mul, one_mul]
  omega

/-- The number of roofs at or above a threshold controls the total length. -/
theorem factorial_tail {n : ℕ} (h : Fin n → ℕ) (weak : ∀ i, degree h i ≤ h i) (k : ℕ) :
    n+1 ≤ (k+1).factorial*((upperLevels h k).card+1) := by
  induction k with
  | zero => simp [upperLevels]
  | succ k ih =>
    have next := Nat.mul_le_mul_left (k+1).factorial (tail_step h weak k)
    calc
      n+1 ≤ _ := ih.trans next
      _ = _ := by rw [Nat.factorial_succ (k+1)]; ring

/-- A valid skyline of maximum height at most H has length at most (H+2)!-1. -/
theorem bounded_height_length {n H : ℕ} (h : Fin n → ℕ) (hv : Valid h)
    (hm : ∀ i, h i ≤ H) : n+1 ≤ (H+2).factorial := by
  have weak (i : Fin n) : degree h i ≤ h i := by rw [degree_agrees, hv]
  have empty : upperLevels h (H+1) = ∅ := by
    ext i
    simp only [upperLevels,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    have := hm i
    omega
  simpa [empty] using factorial_tail h weak (H+1)

end SkylineBlocks
