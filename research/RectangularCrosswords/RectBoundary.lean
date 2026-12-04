import RectCapacity

/-! Exactly packed separator rows expose at least k-1 columns in the boundary strips. -/
namespace RectBoundary
open Finset RectResidues RectLines RectCapacity
open WeakLines (Line starts count whites blacks color_partition)

theorem previous_mul {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : (k-1)*t+t=k*t := by
  rw [← Nat.succ_mul]
  congr 1; omega

theorem end_intervals {k n a b : ℕ} (hk : 2 ≤ k) (aPos : 1 ≤ a) (aMax : a ≤ k)
    (bMax : b+k<n) (distance : n+a ≤ b+2*k+1) (apart : 2*k ≤ n) :
    ∃ J : Finset ℕ, J.card=k-1 ∧ ∀ i ∈ J,
      nearEnd k n i ∧ ((a ≤ i ∧ i<a+k) ∨ (b ≤ i ∧ i<b+k)) := by
  let L := Ico a k
  let R := Ico (n-k) (n-k+(a-1))
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro i li ri
    obtain ⟨_,u⟩ := mem_Ico.mp li
    obtain ⟨l,_⟩ := mem_Ico.mp ri
    omega
  refine ⟨L ∪ R,?_,?_⟩
  · rw [card_union_of_disjoint dis]
    simp only [L,R,Nat.card_Ico]
    omega
  · intro i hi
    rcases mem_union.mp hi with li|ri
    · obtain ⟨l,u⟩ := mem_Ico.mp li
      exact ⟨⟨by omega,Or.inl u⟩,Or.inl ⟨l,by omega⟩⟩
    · obtain ⟨l,u⟩ := mem_Ico.mp ri
      exact ⟨⟨by omega,Or.inr (by omega)⟩,Or.inr ⟨by omega,by omega⟩⟩

theorem boundary_pattern {k t : ℕ} {w : Line} {C : Finset ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (full : Minimum k (span k t) w) (one : loss k t w=1) (many : C.card=t+k)
    (out : C ⊆ ordinary k t) (black : ∀ i ∈ C, w i=false) :
    w 0=false ∧ w (span k t-1)=false ∧
    ∃ J : Finset ℕ, J.card=k-1 ∧ ∀ i ∈ J, nearEnd k (span k t) i ∧ w i=true := by
  let n := span k t
  have dim : n=(k+1)*t+k := rfl
  have wide : n=k*t+t+k := by dsimp [n,span]; rw [Nat.succ_mul]
  have runs : count n w=t := by unfold loss at one; change t+1-count n w=1 at one; omega
  have sub : C ⊆ blacks n w := fun i hi =>
    mem_filter.mpr ⟨mem_range.mpr (mem_ordinary.mp (out hi)).1,black i hi⟩
  have Ceq := tight_blacks full one many sub
  have color := color_partition n w
  rw [←Ceq,many] at color
  have whiteSize : (whites n w).card=k*count n w := by rw [runs]; omega
  have cover : (starts n w).biUnion (window k) = whites n w :=
    eq_of_subset_of_card_le (windows_white full) (by rw [windows_size full,whiteSize])
  have room := exterior_room (w:=w) out black
  rw [many,Nat.mul_succ] at room
  have trim := previous_mul (by omega : 1 ≤ k) t
  have phases : ∀ j, (k+1)*j ∉ starts n w :=
    no_aligned_start (by omega) full (by change (extWhites k t w).card ≤ (k-1)*count n w; rw [runs]; omega)
  have ends (i : ℕ) (hi : i<n) (edge : i=0 ∨ i=n-1) : w i=false := by
    cases eq : w i with
    | false => rfl
    | true =>
      have hit : i ∈ whites n w := mem_filter.mpr ⟨mem_range.mpr hi,eq⟩
      rw [←cover] at hit
      obtain ⟨s,hs,win⟩ := mem_biUnion.mp hit
      obtain ⟨l,u⟩ := mem_Ico.mp win
      have fit : s+k ≤ n := (full _ hs).1
      rcases edge with z|last
      · exact False.elim (phases 0 (by simpa [show s=0 by omega] using hs))
      · exact False.elim (phases t (by rwa [show (k+1)*t=s by omega]))
  refine ⟨ends 0 (by omega) (Or.inl rfl),ends (n-1) (by omega) (Or.inr rfl),?_⟩
  obtain ⟨f,mem,travel⟩ := ordered full
  have start := mem 0 (by change 0<count n w; omega)
  have last := mem (t-1) (by change t-1<count n w; omega)
  have far := travel 0 (t-1) (by change 0+(t-1)<count n w; omega)
  simp only [Nat.zero_add] at far
  have not0 : f 0 ≠ 0 := by
    intro eq
    exact phases 0 (by simpa [eq] using start)
  have fits : f (t-1)+k ≤ n := (full _ last).1
  have inside : f (t-1)+k < n := by
    by_contra! bad
    exact phases t (by rwa [show (k+1)*t=f (t-1) by omega])
  have split : (k+1)*(t-1)+(k+1)=(k+1)*t := by
    rw [← Nat.mul_succ]
    congr 1; omega
  obtain ⟨J,card,members⟩ := end_intervals (a:=f 0) (b:=f (t-1)) (n:=n) hk
    (by omega) (by omega) inside (by omega) (by omega)
  refine ⟨J,card,?_⟩
  intro i hi
  obtain ⟨near,first|back⟩ := members i hi
  · exact ⟨near,(full _ start).2 i first.1 first.2⟩
  · exact ⟨near,(full _ last).2 i back.1 back.2⟩

end RectBoundary
