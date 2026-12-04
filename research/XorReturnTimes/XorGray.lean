import XorGrayBits
import XorPlanes
import XorLengths

/-! Gray-coordinate formulas for every return and for the individual visit counters. -/
namespace XorGray
open XorFlags XorDyadic XorGrayBits XorPlanes XorReturns XorLengths Finset

/-- Unit Gray differences in the n transitions among the final n+1 labels below k. -/
def axes (k : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (axis (k - (n + 1))) (axes k n)

theorem axes_interval {k n r : ℕ} (h : n + 1 ≤ k) :
    r ∈ axes k n ↔ ∃ t, k - (n + 1) < t ∧ t < k ∧ axis t = r := by
  induction n with
  | zero => simp only [axes, notMem_empty, false_iff]; rintro ⟨t, lo, hi, _⟩; omega
  | succ n ih =>
    rw [axes, mem_insert, ih (by omega)]
    constructor
    · rintro (eq|⟨t, lo, hi, eq⟩)
      · exact ⟨k - (n + 1), by omega, by omega, eq.symm⟩
      · exact ⟨t, by omega, hi, eq⟩
    · rintro ⟨t, lo, hi, eq⟩
      by_cases e : t = k - (n + 1)
      · exact Or.inl (e ▸ eq.symm)
      · exact Or.inr ⟨t, by omega, hi, eq⟩

theorem image_grow (s : Finset ℕ) (a : ℕ) : (grow s a).image gray = grow (s.image gray) (gray a) := by
  simp only [grow, image_union, image_image, Function.comp_def, gray_linear]

theorem image_closed (k n : ℕ) : Closed ((flag k n).image gray) := by
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a ^^^ b, closed_flag k n _ ha _ hb, gray_linear _ _⟩

/-- The transformed suffix span is a coordinate space together with its translate. -/
theorem coordinates (k n : ℕ) (bound : n + 1 ≤ k) :
    (flag k (n + 1)).image gray = grow (plane (axes k n)) (gray (k - 1)) := by
  induction n with
  | zero =>
    rw [flag, image_grow, flag, axes, plane_empty]
    simp [gray]
  | succ n ih =>
    let t := k - (n + 1)
    have pos : 0 < t := by dsimp [t]; omega
    have eq : k - (n + 1 + 1) = t - 1 := by dsimp [t]; omega
    have old : t ∈ flag k (n + 1) := generated_label (by rfl) (by dsimp [t]; omega)
    have g := mem_image_of_mem gray old
    have d : gray (t - 1) ^^^ gray t = 2 ^ axis t := by rw [Nat.xor_comm, adjacent t pos]
    rw [flag, image_grow, eq, change_generator (image_closed k (n + 1)) g, d, ih (by omega), commute, plane_insert]
    rfl

theorem gray_rank (k n : ℕ) (h : n + 1 ≤ k) : (flag k (n + 1)).card =
    2 ^ ((axes k n).card + (if equivBitIndices (gray (k - 1)) ⊆ axes k n then 0 else 1)) := by
  rw [← card_image_of_injective (flag k (n + 1)) gray_injective, coordinates k n h, coset_card]

theorem gray_return (k : ℕ) : stamp k = ∑ n ∈ range k,
    2 ^ ((axes k n).card + (if equivBitIndices (gray (k - 1)) ⊆ axes k n then 0 else 1)) := by
  rw [prefix_all, spanPrefix]
  apply sum_congr rfl
  exact fun n hn => gray_rank _ _ (mem_range.mp hn)

theorem gray_membership {k n x : ℕ} (h : n + 1 ≤ k) : x ∈ flag k (n + 1) ↔
    equivBitIndices (gray x) ⊆ axes k n ∨ equivBitIndices (gray (x ^^^ (k - 1))) ⊆ axes k n := by
  have inImage : x ∈ flag k (n + 1) ↔ gray x ∈ (flag k (n + 1)).image gray := by
    refine ⟨mem_image_of_mem _, ?_⟩
    intro hx
    obtain ⟨y, hy, eq⟩ := mem_image.mp hx
    exact gray_injective eq ▸ hy
  rw [inImage, coordinates k n h, mem_grow, mem_plane, mem_plane, gray_linear]

end XorGray
