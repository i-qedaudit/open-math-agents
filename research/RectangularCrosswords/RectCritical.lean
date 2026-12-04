import RectCharges
import WeakCapacity

/-! When a direction reaches the critical number of maximal lines, the boundary spends at least two more units. -/
namespace RectCritical
open Finset RectResidues RectLines RectCapacity RectBoundary RectGrid RectSurplus RectCharges
open WeakLines (count blacks)
open WeakGrid (Board transpose)

def faulty (k r c : ℕ) (g : Board) : Finset ℕ :=
  (separators k r).filter fun i => 2 ≤ loss k c (g i)

theorem faulty_count (k r c : ℕ) (g : Board) : (faulty k r c g).card ≤ extraTotal k r c g 0 := by
  have sub : faulty k r c g ⊆ range (span k r) :=
    fun _ hi => mem_range.mpr (mem_separators.mp (mem_filter.mp hi).1).1
  have point (i : ℕ) (hi : i ∈ faulty k r c g) : 1 ≤ extraAt k r c g 0 i := by
    have bound := (mem_filter.mp hi).2
    unfold extraAt base
    by_cases mx : i ∈ maxima k r c g <;> simp only [mx,ite_true,ite_false,ite_self,Nat.add_zero] <;> omega
  simpa using add_extras sub point

theorem clean_exists {k r c : ℕ} {g : Board} (er : Eligible k r) (h : Legal k (span k r) (span k c) g)
    (rows : maxima k r c g ⊆ ordinary k r) (few : (faulty k r c g).card ≤ 1) :
    ∃ i ∈ separators k r, loss k c (g i)=1 := by
  by_contra! none
  have sub : separators k r ⊆ faulty k r c g := by
    intro i hi
    have d := loss_pos h (mem_separators.mp hi).1 (special_nonmax rows hi)
    have ne := none i hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  have bound := card_le_card sub
  rw [separator_card] at bound
  have := eligible_three er
  omega

theorem boundary_excess {k r c j f : ℕ} {g : Board} (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) (rows : maxima k r c g ⊆ ordinary k r)
    (many : (maxima k c r (transpose g)).card=c+k)
    (left : 0 ∈ maxima k c r (transpose g)) (right : span k c-1 ∈ maxima k c r (transpose g))
    (near : nearEnd k (span k c) j) (missing : j ∉ maxima k c r (transpose g))
    (few : (faulty k r c g).card ≤ 1) : r-2 ≤ extraAt k c r (transpose g) f j := by
  have sub : blacks (span k r) (transpose g j) ⊆ faulty k r c g := by
    intro i hi
    obtain ⟨ir,bk⟩ := mem_filter.mp hi
    have inside := mem_range.mp ir
    change g i j=false at bk
    by_cases sep : i ∈ separators k r
    · refine mem_filter.mpr ⟨sep,?_⟩
      have positive := loss_pos h inside (special_nonmax rows sep)
      by_contra! small
      have eq := tight_blacks (h.1 i inside) (by omega) many (forced_subset h sep)
      apply missing
      rw [eq]
      exact mem_filter.mpr ⟨mem_range.mpr near.1,bk⟩
    · have outside : i%(k+1) ≠ k := fun eq => sep (mem_separators.mpr ⟨inside,eq⟩)
      have first := max_entry (legal_transpose h) left inside
      have finalCell := max_entry (legal_transpose h) right inside
      have widthPos : 0<span k c := (mem_maxima.mp left).1
      have white : g i j=true := white_ends widthPos (h.1 i inside)
        (by simpa [transpose,outside] using first) (by simpa [transpose,outside] using finalCell) near
      simp [bk] at white
  have limit := (card_le_card sub).trans few
  have two := WeakCapacity.clue_bound (span k r) (transpose g j)
  have unit := ordinary_base (g:=transpose g) (f:=f) ec.2.1 (near_ordinary near) missing
  unfold extraAt
  rw [unit]
  unfold loss
  omega

theorem enough_boundary {k r : ℕ} (er : Eligible k r) : 2 ≤ (k-1)*(r-2) := by
  obtain ⟨hk,kr,more|more⟩ := er
  · exact Nat.mul_le_mul (show 2 ≤ k-1 by omega) (show 1 ≤ r-2 by omega)
  · exact Nat.mul_le_mul (show 1 ≤ k-1 by omega) (show 2 ≤ r-2 by omega)

theorem critical {k r c f : ℕ} {g : Board} (er : Eligible k r) (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) (rows : maxima k r c g ⊆ ordinary k r)
    (cols : maxima k c r (transpose g) ⊆ ordinary k c) (many : (maxima k c r (transpose g)).card=c+k) :
    2 ≤ extraTotal k r c g 0 + extraTotal k c r (transpose g) f := by
  by_contra! small
  have bad := faulty_count k r c g
  have few : (faulty k r c g).card ≤ 1 := by omega
  obtain ⟨i,hi,one⟩ := clean_exists er h rows few
  have valid := h.1 i (mem_separators.mp hi).1
  have eq := tight_blacks valid one many (forced_subset h hi)
  have cLarge := eligible_three ec
  obtain ⟨bl,br,J,card,near⟩ :=
    boundary_pattern (w:=g i) er.1 (by omega) valid one many cols (fun j hj => forced_black h hi hj)
  have widthPos : 0<span k c := by have := er.1; unfold span; omega
  have left : 0 ∈ maxima k c r (transpose g) := by rw [eq]; exact mem_filter.mpr ⟨mem_range.mpr widthPos,bl⟩
  have right : span k c-1 ∈ maxima k c r (transpose g) := by
    rw [eq]; exact mem_filter.mpr ⟨mem_range.mpr (by omega),br⟩
  have charge (j : ℕ) (hj : j ∈ J) : r-2 ≤ extraAt k c r (transpose g) f j := by
    obtain ⟨atEnd,white⟩ := near j hj
    apply boundary_excess ec h rows many left right atEnd _ few
    intro jm
    have black := forced_black h hi jm
    simp [black] at white
  have total := add_extras (fun j hj => mem_range.mpr (near j hj).1.1) charge
  rw [card] at total
  have required := enough_boundary er
  omega

end RectCritical
