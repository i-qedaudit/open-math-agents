import XorDyadic

/-! Consecutive integers have Gray words differing in the unit bit of their binary valuation. -/
namespace XorGrayBits
open XorFlags XorDyadic Finset

def gray (x : ℕ) := x ^^^ (x / 2)

theorem gray_linear (x y : ℕ) : gray (x ^^^ y) = gray x ^^^ gray y := by
  simp only [gray, Nat.xor_div_two]
  ac_rfl

theorem gray_injective : Function.Injective gray := by
  intro x y eq
  have zero : gray (x ^^^ y) = 0 := by rw [gray_linear, eq, Nat.xor_self]
  unfold gray at zero
  have e := congrArg (· ^^^ ((x ^^^ y) / 2)) zero
  simp only [cancel, Nat.zero_xor] at e
  have z : x ^^^ y = 0 := by omega
  have s := congrArg (· ^^^ y) z
  simpa only [cancel, Nat.zero_xor] using s

theorem carry_mask (r a : ℕ) :
    (2 ^ (r + 1) * a + 2 ^ r) ^^^ (2 ^ (r + 1) * a + (2 ^ r - 1)) = 2 ^ (r + 1) - 1 := by
  have p := Nat.two_pow_pos r
  have s : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
  have lo : 2 ^ r < 2 ^ (r + 1) := by omega
  have lo' : 2 ^ r - 1 < 2 ^ (r + 1) := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul_add a lo i, Nat.testBit_two_pow_mul_add a lo' i,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases h : i < r + 1
  · by_cases eq : r = i
    · subst i
      simp
    · have lt : i < r := by omega
      simp [h, eq, lt]
  · simp [h]

theorem gray_mask (r : ℕ) : gray (2 ^ (r + 1) - 1) = 2 ^ r := by
  have p := Nat.two_pow_pos r
  have d : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by rw [pow_succ]; omega
  unfold gray
  rw [d]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases lt : i < r
  · have l : i < r + 1 := by omega
    simp [lt, l, ne_of_gt lt]
  · by_cases eq : r = i
    · subst i; simp
    · have h : ¬i < r + 1 := by omega
      simp [eq, h, lt]

theorem gray_change (r a : ℕ) :
    gray (2 ^ r * (2 * a + 1)) ^^^ gray (2 ^ r * (2 * a + 1) - 1) = 2 ^ r := by
  have p := Nat.two_pow_pos r
  have t : 2 ^ r * (2 * a + 1) = 2 ^ (r + 1) * a + 2 ^ r := by rw [pow_succ]; ring
  have u : 2 ^ r * (2 * a + 1) - 1 = 2 ^ (r + 1) * a + (2 ^ r - 1) := by rw [t]; omega
  rw [u, t, ← gray_linear, carry_mask, gray_mask]

def axis (t : ℕ) := (gray t ^^^ gray (t - 1)).log2

theorem axis_of_odd (r a : ℕ) : axis (2 ^ r * (2 * a + 1)) = r := by
  rw [axis, gray_change, Nat.log2_two_pow]

theorem adjacent (t : ℕ) (pos : 0 < t) : gray t ^^^ gray (t - 1) = 2 ^ axis t := by
  obtain ⟨r, o, ⟨a, odd⟩, eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt pos)
  have e : t = 2 ^ r * (2 * a + 1) := by rw [eq, odd]
  rw [e, axis_of_odd, gray_change]

end XorGrayBits
