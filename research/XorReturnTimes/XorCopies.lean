import XorReturns
import XorDyadic

/-! On first entering the upper half the walk exactly replays its lower-half prefix. -/
namespace XorCopies
open XorFlags XorWalk XorReturns XorDyadic Finset

/-- Zero-based time of the first arrival in the upper dyadic half. -/
def shift (m : ℕ) := stamp (2 ^ m) + 1

theorem inside (m : ℕ) {t : ℕ} (h : t ≤ stamp (2 ^ m)) : value t < 2 ^ m := by
  rcases lt_or_eq_of_le h with lt|rfl
  · have f := current_free (good lt.le) lt
    have inFlag := cap_in_flag (Nat.zero_lt_of_lt f)
    rw [flag_full, mem_range] at inFlag
    exact inFlag
  · rw [(terminal _).1]
    positivity

/-- Throughout the copied excursion the vertices and all local visit counts translate together. -/
theorem copy (m : ℕ) {t : ℕ} (ht : t ≤ stamp (2 ^ m)) :
    value (shift m + t) = 2 ^ m ^^^ value t ∧ ∀ x, x < 2 ^ m → count (shift m + t) (2 ^ m ^^^ x) = count t x := by
  induction t with
  | zero =>
    obtain ⟨z, c⟩ := terminal (2 ^ m)
    constructor
    · simp only [shift, Nat.add_zero, next, z, c, cap_zero, Nat.zero_xor]
      change 2 ^ m = 2 ^ m ^^^ 0
      simp
    · intro x hx
      have outside : 2 ^ m ^^^ x ∉ flag (2 ^ m) (2 ^ m) := by rw [flag_full, mem_range, high_xor hx]; omega
      have nil : cap (2 ^ m) (2 ^ m ^^^ x) = 0 := by by_contra! non; exact outside (cap_in_flag (by omega))
      simp only [shift, Nat.add_zero, count_succ, c, z, nil, zero_add]
      have far : 0 ≠ 2 ^ m ^^^ x := by rw [high_xor hx]; positivity
      simp [mark, far, count, walk]
  | succ t ih =>
    have prev := Nat.le_of_succ_le ht
    obtain ⟨v, c⟩ := ih prev
    have ip := inside m prev
    constructor
    · rw [← Nat.add_assoc, next, next, v, c (value t) ip, Nat.xor_assoc]
    · intro x hx
      rw [← Nat.add_assoc, count_succ, count_succ, v, c x hx]
      by_cases eq : value t = x
      · rw [eq]
        simp [mark]
      · have ne : 2 ^ m ^^^ value t ≠ 2 ^ m ^^^ x := fun h => eq (left_cancel h)
        simp [mark, ne, eq]

theorem translated_visit (m : ℕ) {t x r : ℕ} (ht : t ≤ stamp (2 ^ m)) (v : AtVisit x r t) :
    AtVisit (2 ^ m + x) r (shift m + t) := by
  have hx := inside m ht
  rw [v.1] at hx
  obtain ⟨a, b⟩ := copy m ht
  rw [v.1, high_xor hx] at a
  exact ⟨a, by rw [← high_xor hx, b x hx, v.2]⟩

end XorCopies
