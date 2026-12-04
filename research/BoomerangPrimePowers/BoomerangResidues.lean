import BoomerangMatrix

/-! A noninteger run projects a primitive pair to the first coordinate modulo p. -/
namespace BoomerangResidues
open BoomerangWalk BoomerangMatrix

def vector (D a b : ℕ) : Pair := ((a : ℚ) / D, (b : ℚ) / D)
def UnitFirst (p D : ℕ) (z : Pair) := ∃ a b, ¬ p ∣ a ∧ z = vector D a b

/-- Modulo p the numerator vector lies on the first axis, with a common denominator divisible by p. -/
def Projected (p : ℕ) (z : Pair) :=
  ∃ D a b : ℕ, 0 < D ∧ p ∣ D ∧ ¬ p ∣ a ∧ p ∣ b ∧ z = vector D a b

def Shape (m : Frame) := 0 < m.a ∧ (m = unit ∨ 0 < m.b)

/-- An integral matrix block following the most recent nonintegral run. -/
def Block (p : ℕ) (v : Pair) := ∃ m z, Shape m ∧ 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ Projected p z ∧ v = act m z

theorem normalized {p r : ℕ} (prime : p.Prime) (e : ℕ) (frac : ¬ p ^ e ∣ r) :
    ∃ u v : ℕ, 0 < v ∧ ¬ p ∣ u ∧ p ∣ v ∧ (r : ℚ) / (p ^ e : ℕ) = (u : ℚ) / v := by
  let n := p ^ e
  have pn : 0 < n := pow_pos prime.pos _
  obtain ⟨g, u, v, pg, co, hr, hn⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right r pn)
  have pv : 0 < v := by rcases Nat.eq_zero_or_pos v with z|z <;> simp_all
  have sub : v ∣ p ^ e := ⟨g, hn⟩
  obtain ⟨j, _, vj⟩ := (Nat.dvd_prime_pow prime).mp sub
  have nz : j ≠ 0 := by
    rintro rfl
    simp at vj
    exact frac (by change n ∣ r; rw [hr, hn, vj]; simp)
  have dv : p ∣ v := by rw [vj]; exact dvd_pow_self _ nz
  refine ⟨u, v, pv, fun du => Nat.not_coprime_of_dvd_of_dvd prime.one_lt du dv co, dv, ?_⟩
  change (r : ℚ) / n = _
  rw [hr, hn]
  have g' : (g : ℚ) ≠ 0 := by positivity
  push_cast
  exact mul_div_mul_right _ _ g'

theorem project {p r D : ℕ} (prime : p.Prime) (e : ℕ) (frac : ¬ p ^ e ∣ r)
    {z : Pair} (unitInput : UnitFirst p D z) (pd : 0 < D) :
    Projected p (tilt ((r : ℚ) / (p ^ e : ℕ)) z) := by
  obtain ⟨u, v, pv, nu, dv, eq⟩ := normalized prime e frac
  obtain ⟨a, b, na, rfl⟩ := unitInput
  have dis : ¬ p ∣ u * a + v * b := by
    intro hit
    have h := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dv b)).mpr hit
    exact (prime.dvd_mul.mp h).elim nu na
  refine ⟨v * D, u * a + v * b, v * a, Nat.mul_pos pv pd, dvd_mul_of_dvd_left dv _, dis, dvd_mul_of_dvd_left dv _, ?_⟩
  rw [eq]
  have v' : (v : ℚ) ≠ 0 := by positivity
  have d' : (D : ℚ) ≠ 0 := by positivity
  simp only [tilt, vector, Nat.cast_mul, Nat.cast_add, Prod.mk.injEq]
  constructor <;> field_simp

theorem start_block {p : ℕ} {z : Pair} (a : 1 ≤ z.1) (b : 1 ≤ z.2) (h : Projected p z) : Block p z := by
  exact ⟨unit, z, ⟨by decide, Or.inl rfl⟩, a, b, h, by simp [act, unit]⟩

theorem extend_block {p u : ℕ} {z : Pair} (pos : 0 < u) (block : Block p z) : Block p (tilt u z) := by
  obtain ⟨m, v, ⟨ma, shape⟩, a, b, h, rfl⟩ := block
  refine ⟨prepend u 1 m, v, ⟨?_, Or.inr ?_⟩, a, b, h, ?_⟩
  · change 0 < u * m.a + 1 * m.c
    have := Nat.mul_pos pos ma
    omega
  · change 0 < u * m.b + 1 * m.d
    rcases shape with rfl|l
    · simp [unit]
    · have := Nat.mul_pos pos l
      omega
  · simp only [act, prepend, tilt, Nat.cast_add, Nat.cast_mul, one_mul, Prod.mk.injEq]
    constructor
    · ring
    · trivial

/-- An integer block cannot annihilate the leading residue while its output stays below p+1. -/
theorem block_first {p : ℕ} (prime : p.Prime) {v : Pair} (bound : v.1 ≤ p) (block : Block p v) :
    ∃ D : ℕ, 0 < D ∧ p ∣ D ∧ UnitFirst p D v := by
  obtain ⟨m, z, ⟨ma, sh⟩, za, zb, h, rfl⟩ := block
  have small : m.a < p := by
    rcases sh with rfl|mb
    · exact prime.one_lt
    · change (m.a : ℚ) * z.1 + m.b * z.2 ≤ p at bound
      have left := mul_le_mul_of_nonneg_left za (Nat.cast_nonneg (α := ℚ) m.a)
      have right := mul_le_mul_of_nonneg_left zb (Nat.cast_nonneg (α := ℚ) m.b)
      have b : (0 : ℚ) < m.b := by exact_mod_cast mb
      exact_mod_cast (by nlinarith : (m.a : ℚ) < p)
  obtain ⟨D, a, b, pd, dD, da, db, rfl⟩ := h
  refine ⟨D, pd, dD, m.a * a + m.b * b, m.c * a + m.d * b, ?_, ?_⟩
  · intro dv
    have hit := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right db m.b)).mpr dv
    exact (prime.dvd_mul.mp hit).elim (fun h => small.not_ge (Nat.le_of_dvd ma h)) da
  · have nz : (D : ℚ) ≠ 0 := by positivity
    simp only [act, vector, Nat.cast_add, Nat.cast_mul, Prod.mk.injEq]
    constructor <;> field_simp

theorem nonintegral_first {p q : ℕ} {v : Pair} (unit : ∃ D : ℕ, 0 < D ∧ p ∣ D ∧ UnitFirst p D v) :
    v.1 ≠ (q : ℚ) := by
  obtain ⟨D, pd, dD, a, b, na, rfl⟩ := unit
  intro eq
  change (a : ℚ) / D = q at eq
  have e : a = q * D := by exact_mod_cast (div_eq_iff (by positivity : (D : ℚ) ≠ 0)).mp eq
  exact na (e ▸ dvd_mul_of_dvd_right dD q)

end BoomerangResidues
