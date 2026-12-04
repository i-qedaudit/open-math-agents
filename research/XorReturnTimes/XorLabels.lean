import XorDominance
import XorPrefixCount
import XorVisits

/-! First positions of labels, their repeated blocks, and the first three visit delays. -/
namespace XorLabels
open XorFlags XorWalk XorReturns XorDominance XorCopies XorLengths XorDyadic XorVisits XorPrefixCount

theorem repeated_label (m : ℕ) {t : ℕ} (ht : t ≤ stamp (2 ^ m)) : label (shift m + t) = label t := by
  obtain ⟨v, c⟩ := copy m ht
  simp only [label, v, c _ (inside _ ht)]

theorem after_two_blocks (m : ℕ) : label (2 * shift m) = 2 ^ m + 1 := by
  let L := stamp (2 ^ m)
  have a := (copy m (t := L) le_rfl).1
  have z : value L = 0 := (terminal _).1
  have b := repeated_label m (t := L) le_rfl
  have last : label L = 2 ^ m := (record _).1
  have v : value (shift m + L + 1) = 0 := by
    rw [next, show count (shift m + L) (value (shift m + L)) = label (shift m + L) from rfl, b, last, a, z]
    simp
  have lo : 0 < 2 ^ m := Nat.two_pow_pos _
  have freeze := frozen m (x := 0) (t := L + 1) lo le_rfl
  have t : 2 * shift m = shift m + (L + 1) := by dsimp [shift, L]; omega
  rw [label, t, ← Nat.add_assoc, v, Nat.add_assoc, freeze, cap_zero]
  rfl

theorem second_delay (x : ℕ) : delay 1 x = 1 := by
  obtain ⟨v, c⟩ := at_time x 0
  have after : AtVisit x 1 (time x 0 + 1) := by
    constructor
    · rw [next, v, c, Nat.xor_zero]
    · simp [count_succ, v, c, mark]
  simp [delay, identified after]

end XorLabels
