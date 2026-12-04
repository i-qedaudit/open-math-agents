import RectLines

/-! Counting the first k cells of each run, including those off the separator indices. -/
namespace RectCapacity
open Finset RectResidues RectLines
open WeakLines (Line starts count whites blacks color_partition)

def window (k s : ℕ) : Finset ℕ := Ico s (s+k)
def marks (k s : ℕ) : Finset ℕ := (window k s).filter fun i => i%(k+1) ≠ k
def extWhites (k t : ℕ) (w : Line) : Finset ℕ := (ordinary k t).filter fun i => w i=true

theorem window_card (k s : ℕ) : (window k s).card=k := by simp [window]

theorem marks_lower (k s : ℕ) : k-1 ≤ (marks k s).card := by
  let M := (window k s).filter (fun i => i%(k+1)=k)
  have few : M.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨wi,ei⟩ := mem_filter.mp hi
    obtain ⟨wj,ej⟩ := mem_filter.mp hj
    obtain ⟨l,u⟩ := mem_Ico.mp wi
    obtain ⟨l',u'⟩ := mem_Ico.mp wj
    rcases lt_trichotomy i j with lt|eq|gt
    · have := same_separated lt (ei.trans ej.symm)
      omega
    · exact eq
    · have := same_separated gt (ej.trans ei.symm)
      omega
  have total := card_filter_add_card_filter_not (s:=window k s) (fun i => i%(k+1)=k)
  change M.card+(marks k s).card=(window k s).card at total
  rw [window_card] at total
  omega

theorem aligned_marks (k j : ℕ) : (marks k ((k+1)*j)).card=k := by
  have eq : marks k ((k+1)*j)=window k ((k+1)*j) := by
    apply filter_true_of_mem
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    let r := i-(k+1)*j
    have rlt : r<k := by dsimp [r]; omega
    have pos : i=(k+1)*j+r := by dsimp [r]; omega
    exact pos ▸ (show ((k+1)*j+r)%(k+1) ≠ k by rw [block_residue _ _ rlt.le]; omega)
  rw [eq,window_card]

theorem windows_disjoint {k n : ℕ} {w : Line} (full : Minimum k n w) :
    (↑(starts n w) : Set ℕ).PairwiseDisjoint (window k) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro c ci cj
  obtain ⟨l,u⟩ := mem_Ico.mp ci
  obtain ⟨l',u'⟩ := mem_Ico.mp cj
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := spaced full hi hj lt
    omega
  · have := spaced full hj hi gt
    omega

theorem windows_white {k n : ℕ} {w : Line} (full : Minimum k n w) :
    (starts n w).biUnion (window k) ⊆ whites n w := by
  intro i hi
  obtain ⟨s,hs,hit⟩ := mem_biUnion.mp hi
  obtain ⟨l,u⟩ := mem_Ico.mp hit
  have h := full s hs
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),h.2 i l u⟩

theorem windows_size {k n : ℕ} {w : Line} (full : Minimum k n w) :
    ((starts n w).biUnion (window k)).card=k*count n w := by
  rw [card_biUnion (windows_disjoint full)]
  simp [window_card,count,Nat.mul_comm]

theorem white_capacity {k n : ℕ} {w : Line} (full : Minimum k n w) :
    k*count n w ≤ (whites n w).card := by
  rw [←windows_size full]
  exact card_le_card (windows_white full)

theorem sum_marks {k t : ℕ} {w : Line} (full : Minimum k (span k t) w) :
    (∑ s ∈ starts (span k t) w, (marks k s).card) ≤ (extWhites k t w).card := by
  have dis : (↑(starts (span k t) w) : Set ℕ).PairwiseDisjoint (marks k) := by
    intro i hi j hj ne
    exact (windows_disjoint full hi hj ne).mono (filter_subset ..) (filter_subset ..)
  rw [←card_biUnion dis]
  apply card_le_card
  intro i hi
  obtain ⟨s,hs,mem⟩ := mem_biUnion.mp hi
  obtain ⟨hit,phase⟩ := mem_filter.mp mem
  obtain ⟨l,u⟩ := mem_Ico.mp hit
  have h := full s hs
  exact mem_filter.mpr ⟨mem_ordinary.mpr ⟨by omega,phase⟩,h.2 i l u⟩

theorem exterior_capacity {k t : ℕ} {w : Line} (full : Minimum k (span k t) w) :
    (k-1)*count (span k t) w ≤ (extWhites k t w).card := by
  have lower := sum_le_sum (s:=starts (span k t) w) (f:=fun _ => k-1) (fun s _ => marks_lower k s)
  simpa [count,Nat.mul_comm] using lower.trans (sum_marks full)

theorem no_aligned_start {k t : ℕ} {w : Line} (hk : 1 ≤ k) (full : Minimum k (span k t) w)
    (tight : (extWhites k t w).card ≤ (k-1)*count (span k t) w) (j : ℕ) :
    (k+1)*j ∉ starts (span k t) w := by
  intro hs
  have h := sum_lt_sum (s:=starts (span k t) w) (f:=fun _ => k-1)
    (g:=fun i => (marks k i).card) (fun i _ => marks_lower k i)
    ⟨_,hs,by rw [aligned_marks]; omega⟩
  have lower : (k-1)*count (span k t) w < ∑ i ∈ starts (span k t) w, (marks k i).card := by
    simpa [count,Nat.mul_comm] using h
  exact (not_lt_of_ge tight) (lower.trans_le (sum_marks full))

theorem exterior_room {k t : ℕ} {w : Line} {C : Finset ℕ}
    (sub : C ⊆ ordinary k t) (black : ∀ i ∈ C, w i=false) :
    C.card+(extWhites k t w).card ≤ k*(t+1) := by
  have dis : Disjoint C (extWhites k t w) := by
    apply disjoint_left.mpr
    intro i hi hw
    have eq := (mem_filter.mp hw).2
    simp [black i hi] at eq
  rw [←card_union_of_disjoint dis,←ordinary_card]
  exact card_le_card (union_subset sub (filter_subset ..))

theorem tight_blacks {k t : ℕ} {w : Line} {C : Finset ℕ}
    (full : Minimum k (span k t) w) (one : loss k t w=1) (many : C.card=t+k)
    (sub : C ⊆ blacks (span k t) w) : C=blacks (span k t) w := by
  have runs : count (span k t) w=t := by unfold loss at one; omega
  have cap := white_capacity full
  rw [runs] at cap
  have total := color_partition (span k t) w
  have dim : span k t=k*t+t+k := by rw [span,Nat.succ_mul]
  exact eq_of_subset_of_card_le sub (by omega)

end RectCapacity
