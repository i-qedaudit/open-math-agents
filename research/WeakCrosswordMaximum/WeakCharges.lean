import WeakBoundary
import WeakSurplus

/-! Maximal columns force black cells in each row at a separator coordinate. -/
namespace WeakCharges
open Finset WeakLines WeakCapacity WeakBoundary WeakGrid WeakSurplus

def fee (m q : ℕ) : ℕ := (q-(m+1))/2

theorem fee_bound (m q : ℕ) : q ≤ m+2+2*fee m q := by unfold fee; omega

theorem fee_at (m : ℕ) : fee m (m+2) = 0 := by unfold fee; omega

theorem special_nonmax {m i : ℕ} {g : Board} (outside : maxima m g ⊆ ordinary m)
    (hi : i ∈ special m) : i ∉ maxima m g :=
  fun h => (mem_ordinary.mp (outside h)).2 (mem_special.mp hi).2

theorem forced_black {m i c : ℕ} {g : Board} (legal : Legal (size m) g)
    (hi : i ∈ special m) (hc : c ∈ maxima m (transpose g)) : g i c = false := by
  have eq := max_entry (legal_transpose legal) hc (mem_special.mp hi).1
  simpa [transpose,(mem_special.mp hi).2] using eq

theorem forced_subset {m i : ℕ} {g : Board} (legal : Legal (size m) g)
    (hi : i ∈ special m) : maxima m (transpose g) ⊆ blacks (size m) (g i) := by
  intro c hc
  exact mem_filter.mpr ⟨mem_range.mpr (mem_maxima.mp hc).1,forced_black legal hi hc⟩

theorem exterior_fits {m : ℕ} {g : Board} (hm : 4 ≤ m) (legal : Legal (size m) g)
    (rows : maxima m g ⊆ ordinary m) (cols : maxima m (transpose g) ⊆ ordinary m) :
    Fits m g (fee m (maxima m (transpose g)).card) := by
  apply fits_from_special hm legal
  intro i hi
  have ri := (mem_special.mp hi).1
  have white := exterior_capacity (legal.1 i ri)
  have room := exterior_room (w:=g i) (by omega : 1 ≤ m) cols (fun c hc => forced_black legal hi hc)
  have positive := positive_deficit legal ri (special_nonmax rows hi)
  have bound := count_le (legal.1 i ri)
  unfold deficit fee at *
  omega

theorem empty_rows {m : ℕ} {g : Board} (hm : 4 ≤ m) (legal : Legal (size m) g)
    (empty : maxima m g = ∅) : 6*m ≤ totalCost m g+4 := by
  let y := (maxima m (transpose g)).card
  let f := (y-m)/3
  have fits : Fits m g f := by
    apply fits_from_special hm legal
    intro i hi
    have ri := (mem_special.mp hi).1
    have pos := positive_deficit legal ri (by simp [empty])
    have full := legal.1 i ri
    have rooms := white_capacity full
    have total := color_partition (size m) (g i)
    have forced : y ≤ (blacks (size m) (g i)).card := card_le_card (forced_subset legal hi)
    have dim : size m=4*m-1 := rfl
    unfold deficit at *
    dsimp only [f]
    omega
  have a := balance hm fits
  have b := balance hm (fits_zero (legal_transpose legal))
  rw [empty,card_empty,Nat.add_zero] at a
  change cost m (transpose g)+y = _ at b
  have dim : size m=4*m-1 := rfl
  have needed : y ≤ m+2+3*f := by dsimp only [f]; omega
  unfold totalCost
  omega

theorem special_only {m : ℕ} {g : Board} (hm : 4 ≤ m) (legal : Legal (size m) g)
    (rows : maxima m g ⊆ special m) (cols : maxima m (transpose g) ⊆ special m) :
    6*m ≤ totalCost m g+4 := by
  have a := balance hm (fits_zero legal)
  have b := balance hm (fits_zero (legal_transpose legal))
  have x := card_le_card rows
  have y := card_le_card cols
  rw [special_card (by omega)] at x y
  have dim : size m=4*m-1 := rfl
  unfold totalCost
  omega

end WeakCharges
