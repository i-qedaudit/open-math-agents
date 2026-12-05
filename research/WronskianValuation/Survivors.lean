import Positions
import HamiltonPaths
import FieldVandermonde

/-! The total weight of the nonvanishing paths on the finite-field grid. -/

namespace Wronskian
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def pairTail (x : K) (w : List K) := x :: doubled w

omit [Field K] [Fintype K] [DecidableEq K] in
theorem pairTail_injective (x : K) : Function.Injective (pairTail x) := by
  intro a b h
  exact doubled_injective (List.cons.inj h).2

noncomputable def survivors (x : K) : Finset (List K) := (orders (univ.erase x)).image (pairTail x)

theorem survivors_subset (x : K) :
    survivors x ⊆ grid K (2*Fintype.card K-1) := by
  intro ys h
  obtain ⟨w, hw, rfl⟩ := mem_image.mp h
  obtain ⟨hn, he⟩ := mem_orders.mp hw
  have hc := congrArg card he
  rw [List.toFinset_card_of_nodup hn, card_erase_of_mem (mem_univ _), card_univ] at hc
  have hq := Fintype.card_pos (α := K)
  apply mem_grid.mpr
  simp only [pairTail, List.length_cons, doubled_length]
  omega

theorem far_supported (x : K) (ys : List K) (hl : ys ∈ grid K (2*Fintype.card K-1))
    (hf : far (x::ys) ≠ 0) : ys ∈ survivors x := by
  have hlen := mem_grid.mp hl
  have hq := Fintype.card_pos (α := K)
  obtain ⟨u, hu, hn, he⟩ := saturated_word (univ : Finset K) (x::ys) (by simp) hf
    (by simp only [List.length_cons, card_univ]; omega)
  cases u with
  | nil => simp [doubled] at hu
  | cons a u =>
    change x::ys = a::a::doubled u at hu
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    exact mem_image.mpr ⟨u, (cons_mem_orders.mp (mem_orders.mpr ⟨hn,he⟩)).2, rfl⟩

theorem survivor_weight (x : K) (w : List K) (hw : w ∈ orders (univ.erase x)) :
    far (x::pairTail x w) = (gapsFrom x w)⁻¹ := by
  obtain ⟨hn,he⟩ := mem_orders.mp (cons_mem_orders.mpr ⟨mem_univ x, hw⟩)
  apply eq_inv_of_mul_eq_one_left
  exact (far_doubled (x::w)).trans (field_vand_fourth _ hn he)

theorem sum_far_grid (x : K) : (∑ ys ∈ grid K (2*Fintype.card K-1), far (x::ys)) = -1 := by
  calc
    _ = ∑ ys ∈ survivors x, far (x::ys) := by
      apply (sum_subset (survivors_subset x) ?_).symm
      intro ys hys h
      by_contra hf
      exact h (far_supported x ys hys hf)
    _ = ∑ w ∈ orders (univ.erase x), (gapsFrom x w)⁻¹ := by
      rw [survivors, sum_image (pairTail_injective x).injOn]
      apply sum_congr rfl
      exact survivor_weight x
    _ = _ := by rw [path_sum _ _ (notMem_erase _ _), field_difference_product, inv_neg, inv_one]

end Wronskian
