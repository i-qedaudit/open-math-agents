import RectBoundary
import RectSurplus

/-! The smallest separator-line deficit measures the cost imposed by maximal columns. -/
namespace RectCharges
open Finset RectResidues RectLines RectCapacity RectBoundary RectGrid RectSurplus
open WeakLines (count blacks color_partition)
open WeakGrid (Board transpose)

theorem span_sum (k r c : ℕ) : span k r + span k c = k*(r+c)+(r+c)+2*k := by
  unfold span
  ring

theorem special_nonmax {k r c i : ℕ} {g : Board} (rows : maxima k r c g ⊆ ordinary k r)
    (hi : i ∈ separators k r) : i ∉ maxima k r c g :=
  fun v => (mem_ordinary.mp (rows v)).2 (mem_separators.mp hi).2

theorem forced_black {k r c i j : ℕ} {g : Board} (h : Legal k (span k r) (span k c) g)
    (hi : i ∈ separators k r) (hj : j ∈ maxima k c r (transpose g)) : g i j=false := by
  have eq := max_entry (legal_transpose h) hj (mem_separators.mp hi).1
  simpa [transpose,(mem_separators.mp hi).2] using eq

theorem forced_subset {k r c i : ℕ} {g : Board} (h : Legal k (span k r) (span k c) g)
    (hi : i ∈ separators k r) : maxima k c r (transpose g) ⊆ blacks (span k c) (g i) := by
  intro j hj
  exact mem_filter.mpr ⟨mem_range.mpr (mem_maxima.mp hj).1,forced_black h hi hj⟩

theorem min_separator {k r c : ℕ} {g : Board} (er : Eligible k r)
    (h : Legal k (span k r) (span k c) g) (none : ∀ i ∈ separators k r, i ∉ maxima k r c g) :
    ∃ f, Fits k r c g f ∧ ∃ i ∈ separators k r, count (span k c) (g i)+f=c := by
  have nonempty : (separators k r).Nonempty := by
    rw [←one_le_card,separator_card]
    have := eligible_three er
    omega
  obtain ⟨i,hi,minimal⟩ := exists_min_image (separators k r) (fun j => loss k c (g j)) nonempty
  have pos := loss_pos h (mem_separators.mp hi).1 (none i hi)
  let f := loss k c (g i)-1
  have eq : loss k c (g i)=f+1 := by dsimp [f]; omega
  refine ⟨f,fits_separators er.2.1 h (fun j hj => ?_),i,hi,?_⟩
  · have := minimal j hj
    omega
  · unfold loss at eq
    omega

theorem exterior_charge {k r c : ℕ} {g : Board} (er : Eligible k r) (h : Legal k (span k r) (span k c) g)
    (rows : maxima k r c g ⊆ ordinary k r) (cols : maxima k c r (transpose g) ⊆ ordinary k c) :
    ∃ f, Fits k r c g f ∧ (maxima k c r (transpose g)).card+f ≤ c+k+k*f := by
  obtain ⟨f,fits,i,hi,sum⟩ := min_separator er h (fun _ s => special_nonmax rows s)
  refine ⟨f,fits,?_⟩
  have cap := exterior_capacity (h.1 i (mem_separators.mp hi).1)
  have room := exterior_room (w:=g i) cols (fun j jh => forced_black h hi jh)
  rw [Nat.mul_succ] at room
  have amount := congrArg (fun z => (k-1)*z) sum
  change (k-1)*(count (span k c) (g i)+f)=(k-1)*c at amount
  rw [Nat.mul_add] at amount
  have pos : 1 ≤ k := (show 1 ≤ 2 by decide).trans er.1
  have p := previous_mul pos c
  have q := previous_mul pos f
  omega

theorem empty_rows {k r c : ℕ} {g : Board} (er : Eligible k r) (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) (empty : maxima k r c g=∅) :
    k*(r+c)+2 ≤ totalCost k r c g := by
  obtain ⟨f,fits,i,hi,sum⟩ := min_separator er h (fun _ _ => by simp [empty])
  have forced := card_le_card (forced_subset h hi)
  have cap := white_capacity (h.1 i (mem_separators.mp hi).1)
  have total := color_partition (span k c) (g i)
  have dim : span k c = k*c+c+k := by rw [span,Nat.succ_mul]
  have amount := congrArg (fun z => k*z) sum
  change k*(count (span k c) (g i)+f)=k*c at amount
  rw [Nat.mul_add] at amount
  have a := balance er.2.1 fits
  have b := balance ec.2.1 (fits_zero (legal_transpose h))
  rw [empty,card_empty,Nat.add_zero] at a
  rw [Nat.mul_zero] at b
  have dims := span_sum k r c
  have pos := er.1
  unfold totalCost
  omega

theorem special_only {k r c : ℕ} {g : Board} (er : Eligible k r) (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) (rows : maxima k r c g ⊆ separators k r)
    (cols : maxima k c r (transpose g) ⊆ separators k c) : k*(r+c)+2 ≤ totalCost k r c g := by
  have a := balance er.2.1 (fits_zero h)
  have b := balance ec.2.1 (fits_zero (legal_transpose h))
  have x := card_le_card rows
  have y := card_le_card cols
  rw [separator_card] at x y
  rw [Nat.mul_zero] at a b
  have dims := span_sum k r c
  have pos := er.1
  unfold totalCost
  omega

end RectCharges
