import BoomerangWalk

/-! A returning word at denominator p^e scales both coordinates by a positive power of p. -/
namespace BoomerangMatrix
open BoomerangWalk

structure Frame where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def unit : Frame := ⟨1, 0, 0, 1⟩
def prepend (u v : ℕ) (m : Frame) : Frame :=
  ⟨u * m.a + v * m.c, u * m.b + v * m.d, v * m.a, v * m.b⟩
def act (m : Frame) (x : Pair) : Pair :=
  (m.a * x.1 + m.b * x.2, m.c * x.1 + m.d * x.2)
def det (m : Frame) : ℤ := m.a * (m.d : ℤ) - m.b * (m.c : ℤ)

theorem det_step (u v : ℕ) (m : Frame) : det (prepend u v m) = -(v : ℤ) ^ 2 * det m := by
  simp only [det, prepend, Nat.cast_add, Nat.cast_mul]
  ring

def product (n : ℕ) : List ℕ → Frame
  | [] => unit
  | r :: rs => prepend r n (product n rs)

theorem determinant (n : ℕ) (rs : List ℕ) : (det (product n rs)).natAbs = n ^ (2 * rs.length) := by
  induction rs with
  | nil => simp [product, unit, det]
  | cons r rs ih =>
    rw [product, det_step, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast, ih]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one, pow_add]
    ring

theorem scalar_formula {n : ℕ} (pos : 0 < n) (rs : List ℕ) :
    let m := product n rs
    state n rs = (((m.a + m.b : ℕ) : ℚ) / n ^ rs.length,
      ((m.c + m.d : ℕ) : ℚ) / n ^ rs.length) := by
  induction rs with
  | nil => simp [product, unit, state]
  | cons r rs ih =>
    simp only [product, prepend, state, tilt, ih, Nat.cast_add, Nat.cast_mul, List.length_cons, pow_succ]
    have nz : (n : ℚ) ≠ 0 := by positivity
    congr 1 <;> field_simp; ring

/-- A common row sum divides the determinant of an integral two-by-two matrix. -/
theorem row_dvd {m : Frame} (eq : m.a + m.b = m.c + m.d) :
    m.a + m.b ∣ (det m).natAbs := by
  have cast : (m.a : ℤ) + m.b = m.c + m.d := by exact_mod_cast eq
  have h : det m = ((m.a : ℤ) + m.b) * ((m.a : ℤ) - m.c) := by
    unfold det
    linear_combination (m.a : ℤ) * (-cast)
  use ((m.a : ℤ) - m.c).natAbs
  rw [h, Int.natAbs_mul]
  rfl

theorem grows {n : ℕ} (pn : 0 < n) {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ []) :
    2 < (state n rs).1 + (state n rs).2 := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    obtain ⟨a, b⟩ := state_ge_one n rs
    have pr := pos r (by simp)
    have f : (0 : ℚ) < r / (n : ℚ) := by positivity
    change 2 < (r : ℚ) / n * (state n rs).1 + (state n rs).2 + (state n rs).1
    nlinarith only [a, b, mul_pos f (by linarith : 0 < (state n rs).1)]

/-- At a return at prime-power denominator, the common coordinate is a positive power of p. -/
theorem scale_power {p : ℕ} (prime : p.Prime) (e : ℕ) {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ [])
    (eq : (state (p ^ e) rs).1 = (state (p ^ e) rs).2) :
    ∃ h : ℕ, 0 < h ∧ (state (p ^ e) rs).1 = (p : ℚ) ^ h := by
  let n := p ^ e
  let m := product n rs
  have pn : 0 < n := pow_pos prime.pos _
  have den : (0 : ℚ) < (n : ℚ) ^ rs.length := by positivity
  have sf := scalar_formula pn rs
  change state n rs = (((m.a + m.b : ℕ) : ℚ) / (n : ℚ) ^ rs.length,
    ((m.c + m.d : ℕ) : ℚ) / (n : ℚ) ^ rs.length) at sf
  change (state n rs).1 = (state n rs).2 at eq
  have same : m.a + m.b = m.c + m.d := by
    rw [sf] at eq
    exact_mod_cast (div_left_inj' den.ne').mp eq
  have dv := row_dvd same
  change m.a + m.b ∣ (det (product n rs)).natAbs at dv
  rw [determinant, show n ^ (2 * rs.length) = p ^ (e * (2 * rs.length)) by simp [n, pow_mul]] at dv
  obtain ⟨j, _, je⟩ := (Nat.dvd_prime_pow prime).mp dv
  have sc : (state n rs).1 = (p : ℚ) ^ j / p ^ (e * rs.length) := by
    rw [sf]
    simp only [je, n, Nat.cast_pow, pow_mul]
  have g := grows pn pos ne
  rw [← eq] at g
  have strict : (1 : ℚ) < (state n rs).1 := by linarith
  have pg : (1 : ℚ) ≤ p := by exact_mod_cast prime.one_le
  have pp : (0 : ℚ) < p := by exact_mod_cast prime.pos
  have lt : e * rs.length < j := by
    by_contra! le
    have b := pow_le_pow_right₀ pg le
    rw [sc] at strict
    exact (not_lt_of_ge b) ((one_lt_div (pow_pos pp _)).mp strict)
  refine ⟨j - e * rs.length, by omega, ?_⟩
  rw [sc, div_eq_iff (pow_ne_zero _ pp.ne')]
  calc (p : ℚ) ^ j = p ^ ((j - e * rs.length) + e * rs.length) := by congr 1; omega
       _ = _ := pow_add _ _ _

theorem scale_cases {p : ℕ} (prime : p.Prime) (e : ℕ) {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ [])
    (eq : (state (p ^ e) rs).1 = (state (p ^ e) rs).2) :
    (state (p ^ e) rs).1 = p ∨ (p : ℚ) ^ 2 ≤ (state (p ^ e) rs).1 := by
  obtain ⟨h, ph, v⟩ := scale_power prime e pos ne eq
  rcases eq_or_lt_of_le (show 1 ≤ h from ph) with one|lt
  · simp [v, ← one]
  · right
    rw [v]
    exact pow_le_pow_right₀ (by exact_mod_cast prime.one_le) lt

end BoomerangMatrix
