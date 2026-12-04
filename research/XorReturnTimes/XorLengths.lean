import XorDyadic
import XorReturns

/-! Sizes of the binary spans, dyadic return times, and the sharp lower visit count. -/
namespace XorLengths
open XorFlags XorDyadic XorReturns Finset

theorem fit {i m : ℕ} (h : i ≤ 2 ^ m) :
    ∃ q, q ≤ m ∧ i ≤ 2 ^ q ∧ (q = 0 ∨ 2 ^ (q - 1) < i) := by
  let ex : ∃ q : ℕ, i ≤ 2 ^ q := ⟨m, h⟩
  let q := Nat.find ex
  refine ⟨q, Nat.find_min' ex h, Nat.find_spec ex, ?_⟩
  by_cases z : q = 0
  · exact Or.inl z
  · exact Or.inr (Nat.lt_of_not_ge (Nat.find_min ex (show q - 1 < q by omega)))

theorem band_card {m q : ℕ} (h : 2 * q ≤ 2 ^ m) : (band m q).card = 2 * q := by
  have dis : Disjoint (range q) ((range q).image (· ^^^ (2 ^ m - 1))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have ly := mem_range.mp hy
    have lx := mem_range.mp hx
    rw [reflect (by omega : y < 2 ^ m)] at lx
    omega
  rw [band, grow, card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ eq => right_cancel eq), card_range]
  omega

theorem band_fills {m q : ℕ} (small : q ≤ 2 ^ m) (large : 2 ^ m ≤ 2 * q) : band m q = range (2 ^ m) := by
  ext x
  rw [band_iff, mem_range]
  constructor
  · rintro (h|h)
    · omega
    · have lo : x ^^^ (2 ^ m - 1) < 2 ^ m := by omega
      have hm : 2 ^ m - 1 < 2 ^ m := by have := Nat.two_pow_pos m; omega
      simpa only [cancel] using Nat.xor_lt_two_pow lo hm
  · intro lo
    rw [reflect lo]
    omega

theorem quarter (h : ℕ) {i : ℕ} (lo : 2 ^ h < i) (hi : i ≤ 2 ^ (h + 2)) :
    flag (2 ^ (h + 2)) i = range (2 ^ (h + 2)) := by
  have positive := Nat.two_pow_pos h
  have sizes : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
  have two : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have bandeq := flag_band (m := h + 2) (q := h + 1) (i := 2 ^ h + 1) (by omega) (by omega) (by omega)
    (Or.inr (by simp))
  rw [band_fills (by omega) (by omega)] at bandeq
  apply Subset.antisymm (flag_bounded _ hi)
  rw [← bandeq]
  exact increasing _ (by omega)

theorem half (h : ℕ) {i : ℕ} (lo : 2 ^ h ≤ i) (hi : i ≤ 2 ^ (h + 1)) :
    flag (2 ^ (h + 1)) i = range (2 ^ (h + 1)) := by
  cases h with
  | zero =>
    interval_cases i <;> decide
  | succ h =>
    have p := Nat.two_pow_pos h
    have d : 2 ^ h < 2 ^ (h + 1) := by rw [pow_succ]; omega
    exact quarter _ (d.trans_le lo) hi

/-- The first quarter of the span levels has the same sizes at two successive dyadic scales. -/
theorem shared (h : ℕ) {i : ℕ} (pi : 0 < i) (hi : i ≤ 2 ^ h) :
    (flag (2 ^ (h + 2)) i).card = (flag (2 ^ (h + 1)) i).card := by
  obtain ⟨q, le, fit', tight⟩ := fit hi
  have small : 2 ^ q ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) le
  have a : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have b : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
  rw [flag_band (q := q) pi (by omega) fit' tight, flag_band (q := q) pi (by omega) fit' tight,
    band_card (by omega), band_card (by omega)]

def spanPrefix (k n : ℕ) := ∑ i ∈ range n, (flag k (i + 1)).card

theorem prefix_all (k : ℕ) : stamp k = spanPrefix k k := by
  rw [rank_sum, spanPrefix, ← sum_range_reflect (fun i => (flag k (i + 1)).card) k]
  apply sum_congr rfl
  intro i hi
  rw [show k - 1 - i + 1 = k - i by have := mem_range.mp hi; omega]

theorem prefix_tail {k a b : ℕ} (hi : ∀ i, a < i → i ≤ a + b → flag k i = range k) :
    spanPrefix k (a + b) = spanPrefix k a + b * k := by
  simp only [spanPrefix, sum_range_add]
  congr 1
  calc _ = ∑ _i ∈ range b, k := by
        apply sum_congr rfl
        intro i hi'
        have := mem_range.mp hi'
        rw [hi (a + i + 1) (by omega) (by omega), card_range]
       _ = _ := by simp

theorem doubling (h : ℕ) : stamp (2 ^ (h + 2)) = stamp (2 ^ (h + 1)) + 10 * (2 ^ h) ^ 2 := by
  let H := 2 ^ h
  have a : 2 ^ (h + 1) = H + H := by dsimp [H]; rw [pow_succ]; omega
  have b : 2 ^ (h + 2) = H + 3 * H := by dsimp [H]; rw [pow_add]; omega
  have first : spanPrefix (2 ^ (h + 2)) H = spanPrefix (2 ^ (h + 1)) H := by
    apply sum_congr rfl
    intro i hi
    exact shared h (by omega) (mem_range.mp hi)
  have lo := prefix_tail (k := 2 ^ (h + 1)) (a := H) (b := H) (fun i l u => half h l.le (a ▸ u))
  have hi := prefix_tail (k := 2 ^ (h + 2)) (a := H) (b := 3 * H) (fun i l u => quarter h l (b ▸ u))
  rw [← a, ← prefix_all] at lo
  rw [← b, ← prefix_all, first] at hi
  rw [lo, hi, a, b]
  ring

/-- Closed return time when the next label is a power of two at least two. -/
theorem closed_time (m : ℕ) : 6 * stamp (2 ^ (m + 1)) = 5 * (2 ^ (m + 1)) ^ 2 + 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [doubling]
    have a : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have b : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [a]
    rw [b] at ih ⊢
    nlinarith only [ih]

theorem capacity_floor (h : ℕ) {x : ℕ} (hx : x < 2 ^ (h + 2)) : 3 * 2 ^ h ≤ cap (2 ^ (h + 2)) x := by
  have p := Nat.two_pow_pos h
  have a : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
  have lab : active (2 ^ (h + 2)) x (3 * 2 ^ h - 1) := by
    refine ⟨by omega, ?_⟩
    rw [quarter h (i := 2 ^ (h + 2) - (3 * 2 ^ h - 1)) (by omega) (by omega), mem_range]
    exact hx
  have := lt_cap.mpr lab
  omega

theorem capacity_attained (h : ℕ) : cap (2 ^ (h + 2)) (2 ^ h) = 3 * 2 ^ h := by
  have p := Nat.two_pow_pos h
  have a : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
  apply Nat.le_antisymm _ (capacity_floor h (by omega))
  by_contra! gt
  have bad := (lt_cap.mp gt).2
  have eq := flag_band (m := h + 2) (q := h) (i := 2 ^ h) p (by omega) le_rfl (by
    cases h with
    | zero => exact Or.inl rfl
    | succ h => exact Or.inr (by simp only [Nat.add_sub_cancel, pow_succ]; have := Nat.two_pow_pos h; omega))
  rw [show 2 ^ (h + 2) - 3 * 2 ^ h = 2 ^ h by omega, eq, band_iff, reflect (by omega : 2 ^ h < 2 ^ (h + 2))] at bad
  omega

end XorLengths
