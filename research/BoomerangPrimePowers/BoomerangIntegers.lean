import BoomerangWalk

/-! Integer addition runs and their unique Euclidean decoding. -/
namespace BoomerangIntegers
open BoomerangWalk

def whole : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | u :: us => (u * (whole us).1 + (whole us).2, (whole us).1)

def lengths (n : ℕ) (us : List ℕ) := us.map (n * ·)
def Integral (n : ℕ) (rs : List ℕ) := ∃ us, Positive us ∧ rs = lengths n us

theorem positive_tail {r : ℕ} {rs : List ℕ} (pos : Positive (r :: rs)) : Positive rs :=
  fun s h => pos s (List.mem_cons_of_mem _ h)

theorem whole_bounds {us : List ℕ} (pos : Positive us) :
    0 < (whole us).2 ∧ (whole us).2 ≤ (whole us).1 ∧ us.length < (whole us).1 := by
  induction us with
  | nil => decide
  | cons u us ih =>
    obtain ⟨b, a, len⟩ := ih (positive_tail pos)
    have pu := pos u (by simp)
    have mul : (whole us).1 ≤ u * (whole us).1 := by
      simpa using Nat.mul_le_mul_right (whole us).1 (show 1 ≤ u from pu)
    simp only [whole, List.length_cons]
    omega

theorem lengths_pos {n : ℕ} (pn : 0 < n) {us : List ℕ} (pos : Positive us) : Positive (lengths n us) := by
  intro r h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  exact Nat.mul_pos pn (pos s hs)

theorem lengths_sum (n : ℕ) (us : List ℕ) : (lengths n us).sum = n * us.sum := by
  induction us with
  | nil => simp [lengths]
  | cons s us ih => simpa [lengths, Nat.mul_add] using congrArg (n * s + ·) ih

theorem whole_state {n : ℕ} (pn : 0 < n) (us : List ℕ) :
    state n (lengths n us) = (((whole us).1 : ℚ), ((whole us).2 : ℚ)) := by
  induction us with
  | nil => simp [lengths, state, whole]
  | cons s us ih =>
    change tilt (((n * s : ℕ) : ℚ) / n) (state n (lengths n us)) = _
    rw [ih]
    have nz : (n : ℚ) ≠ 0 := by positivity
    simp [tilt, whole, nz]

/-- Reverse the integer runs starting from their final ordered pair. -/
def decode : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, x, y =>
    if y < x then
      let u := (x - 1) / y
      u :: decode fuel y (x - u * y)
    else []

theorem quotient {u a b : ℕ} (pb : 0 < b) (ba : b ≤ a) : (u * a + b - 1) / a = u := by
  have eq : u * a + b - 1 = u * a + (b - 1) := by omega
  rw [eq, Nat.mul_comm u a, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem decode_whole {us : List ℕ} (pos : Positive us) {fuel : ℕ} (hf : us.length ≤ fuel) :
    decode fuel (whole us).1 (whole us).2 = us := by
  induction us generalizing fuel with
  | nil => cases fuel <;> simp [decode, whole]
  | cons u us ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have smaller := positive_tail pos
      have ⟨pb, ba, _⟩ := whole_bounds smaller
      have pu := pos u (by simp)
      have le : (whole us).1 ≤ u * (whole us).1 := by
        simpa using Nat.mul_le_mul_right (whole us).1 (show 1 ≤ u from pu)
      simp only [whole, decode, if_pos (by omega : (whole us).1 < u * (whole us).1 + (whole us).2),
        quotient pb ba, Nat.add_sub_cancel_left]
      exact congrArg (u :: ·) (ih smaller (by simpa using hf))

end BoomerangIntegers
