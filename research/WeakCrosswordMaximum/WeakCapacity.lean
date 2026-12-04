import WeakLines

/-! The first three cells of every clue bound the number of black cells available. -/
namespace WeakCapacity
open Finset WeakLines

def triple (s : ℕ) : Finset ℕ := Icc s (s+2)

def marks (s : ℕ) : Finset ℕ := (triple s).filter fun i => i%4 ≠ 3

theorem triple_card (s : ℕ) : (triple s).card = 3 := by
  rw [triple,Nat.card_Icc]
  omega

theorem mark_card (s : ℕ) : 2 ≤ (marks s).card := by
  have pair : (s%4≠3 ∧ (s+1)%4≠3) ∨ (s%4≠3 ∧ (s+2)%4≠3) ∨
      ((s+1)%4≠3 ∧ (s+2)%4≠3) := by omega
  have enough (a b : ℕ) (ha : a ∈ marks s) (hb : b ∈ marks s) (lt : a<b) :
      2 ≤ (marks s).card := by
    have sub : ({a,b}:Finset ℕ) ⊆ marks s := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ha
      · exact hb
    simpa [lt.ne] using card_le_card sub
  rcases pair with h|h|h
  · apply enough s (s+1) <;> simp [marks,triple,h.1,h.2]
  · apply enough s (s+2) <;> simp [marks,triple,h.1,h.2]
  · apply enough (s+1) (s+2) <;> simp [marks,triple,h.1,h.2]

theorem three_marks {s : ℕ} (phase : s%4=0) : (marks s).card = 3 := by
  have eq : marks s = triple s := by
    apply filter_true_of_mem
    intro i hi
    have h := mem_Icc.mp hi
    omega
  rw [eq,triple_card]

theorem triples_disjoint {n : ℕ} {w : Line} (full : Three n w) :
    (↑(starts n w) : Set ℕ).PairwiseDisjoint triple := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro k h₁ h₂
  obtain ⟨l,u⟩ := mem_Icc.mp h₁
  obtain ⟨l',u'⟩ := mem_Icc.mp h₂
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := spaced full hi hj lt
    omega
  · have := spaced full hj hi gt
    omega

theorem triples_white {n : ℕ} {w : Line} (full : Three n w) :
    (starts n w).biUnion triple ⊆ whites n w := by
  intro i hi
  obtain ⟨s,hs,hit⟩ := mem_biUnion.mp hi
  obtain ⟨l,u⟩ := mem_Icc.mp hit
  have h := full s hs
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),h.2 i l u⟩

theorem triples_size {n : ℕ} {w : Line} (full : Three n w) :
    ((starts n w).biUnion triple).card = 3*count n w := by
  rw [card_biUnion (triples_disjoint full)]
  simp [triple_card,count,Nat.mul_comm]

theorem white_capacity {n : ℕ} {w : Line} (full : Three n w) :
    3*count n w ≤ (whites n w).card := by
  rw [← triples_size full]
  exact card_le_card (triples_white full)

theorem clue_bound (n : ℕ) (w : Line) : count n w ≤ (blacks n w).card + 1 := by
  have sub : starts n w ⊆ insert 0 ((blacks n w).image (fun j => j+1)) := by
    intro s hs
    obtain ⟨sn,_,zero|black⟩ := mem_starts.mp hs
    · simp [zero]
    · by_cases z : s=0
      · simp [z]
      · apply mem_insert_of_mem
        exact mem_image.mpr ⟨s-1,mem_filter.mpr ⟨mem_range.mpr (by omega),black⟩,by omega⟩
  have a := card_le_card sub
  have b := card_insert_le 0 ((blacks n w).image (fun j => j+1))
  have c := card_image_le (s:=blacks n w) (f:=fun j => j+1)
  unfold count
  omega

def exteriorWhites (m : ℕ) (w : Line) : Finset ℕ :=
  (ordinary m).filter fun i => w i=true

theorem sum_marks {m : ℕ} {w : Line} (full : Three (size m) w) :
    (∑ s ∈ starts (size m) w, (marks s).card) ≤ (exteriorWhites m w).card := by
  have dis : (↑(starts (size m) w) : Set ℕ).PairwiseDisjoint marks := by
    intro i hi j hj ne
    exact (triples_disjoint full hi hj ne).mono (filter_subset ..) (filter_subset ..)
  rw [← card_biUnion dis]
  apply card_le_card
  intro i hi
  obtain ⟨s,hs,mem⟩ := mem_biUnion.mp hi
  obtain ⟨tripleMem,phase⟩ := mem_filter.mp mem
  obtain ⟨l,u⟩ := mem_Icc.mp tripleMem
  have h := full s hs
  exact mem_filter.mpr ⟨mem_ordinary.mpr ⟨by omega,phase⟩,h.2 i l u⟩

theorem exterior_capacity {m : ℕ} {w : Line} (full : Three (size m) w) :
    2*count (size m) w ≤ (exteriorWhites m w).card := by
  have lo := sum_le_sum (s:=starts (size m) w) (f:=fun _ => 2) (fun i _ => mark_card i)
  simpa [count,Nat.mul_comm] using lo.trans (sum_marks full)

theorem tight_phase {m s : ℕ} {w : Line} (full : Three (size m) w)
    (tight : (exteriorWhites m w).card ≤ 2*count (size m) w)
    (hs : s ∈ starts (size m) w) : s%4≠0 := by
  intro phase
  have h := sum_lt_sum (s:=starts (size m) w) (f:=fun _ => 2)
    (g:=fun i => (marks i).card) (fun i _ => mark_card i)
    ⟨s,hs,by rw [three_marks phase]; decide⟩
  have high := sum_marks full
  have lo : 2*count (size m) w < ∑ i ∈ starts (size m) w, (marks i).card := by
    simpa [count,Nat.mul_comm] using h
  omega

end WeakCapacity
