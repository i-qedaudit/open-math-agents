import Mathlib

/-! Finite conductances for a positive Jacobi continued fraction and variational tail bounds. -/
namespace EndpointNetwork

noncomputable def series (b y : ℝ) := b*y/(b+y)

theorem split {b y : ℝ} (hb : 0 < b) (hy : 0 < y) (x t : ℝ) :
    b*(x-t)^2+y*t^2 = series b y*x^2 + (b+y)*(t-b*x/(b+y))^2 := by
  have hn : b+y ≠ 0 := (add_pos hb hy).ne'
  unfold series
  field_simp
  ring

theorem positive {b y : ℝ} (hb : 0 < b) (hy : 0 < y) : 0 < series b y :=
  div_pos (mul_pos hb hy) (add_pos hb hy)

theorem bounded {b y : ℝ} (hb : 0 < b) (hy : 0 < y) : series b y < b := by
  unfold series
  apply (div_lt_iff₀ (add_pos hb hy)).mpr
  nlinarith [sq_pos_of_pos hb]

theorem difference {b y z : ℝ} (hb : 0 < b) (hy : 0 < y) (hz : 0 < z) :
    series b z-series b y = b^2*(z-y)/((b+y)*(b+z)) := by
  have ay := (add_pos hb hy).ne'
  have az := (add_pos hb hz).ne'
  unfold series
  field_simp
  ring

theorem monotone {b y z : ℝ} (hb : 0 < b) (hy : 0 < y) (ord : y ≤ z) :
    series b y ≤ series b z := by
  apply sub_nonneg.mp
  rw [difference hb hy (hy.trans_le ord)]
  exact div_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ord))
    (mul_pos (add_pos hb hy) (add_pos hb (hy.trans_le ord))).le

theorem nonexpanding {b y z : ℝ} (hb : 0 < b) (hy : 0 < y) (ord : y ≤ z) :
    series b z-series b y ≤ z-y := by
  have hz := hy.trans_le ord
  rw [difference hb hy hz,div_le_iff₀ (mul_pos (add_pos hb hy) (add_pos hb hz))]
  have p : b^2 ≤ (b+y)*(b+z) := by nlinarith [mul_pos hb hy,mul_pos hb hz,mul_pos hy hz]
  simpa only [mul_comm (b^2)] using mul_le_mul_of_nonneg_left p (sub_nonneg.mpr ord)

noncomputable def shunt (b : ℕ → ℝ) (d : ℝ) (i : ℕ) : ℕ → ℝ → ℝ
  | 0, y => y
  | n+1, y => d+series (b i) (shunt b d (i+1) n y)

theorem shunt_pos (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d y : ℝ}
    (hd : 0 < d) (hy : 0 < y) (i n : ℕ) : 0 < shunt b d i n y := by
  induction n generalizing i with
  | zero => exact hy
  | succ n ih => exact add_pos hd (positive (hb i) (ih (i+1)))

theorem shunt_bounds (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d y z : ℝ} (hd : 0 < d)
    (hy : 0 < y) (ord : y ≤ z) (i n : ℕ) :
    0 ≤ shunt b d i n z-shunt b d i n y ∧ shunt b d i n z-shunt b d i n y ≤ z-y := by
  induction n generalizing i with
  | zero => exact ⟨sub_nonneg.mpr ord,le_rfl⟩
  | succ n ih =>
    have h := ih (i+1)
    have p := shunt_pos b hb hd hy (i+1) n
    have eq : shunt b d i (n+1) z-shunt b d i (n+1) y =
        series (b i) (shunt b d (i+1) n z)-series (b i) (shunt b d (i+1) n y) := by simp [shunt]
    rw [eq]
    exact ⟨sub_nonneg.mpr (monotone (hb i) p (sub_nonneg.mp h.1)),
      (nonexpanding (hb i) p (sub_nonneg.mp h.1)).trans h.2⟩

theorem compose (b : ℕ → ℝ) (d y : ℝ) (i m n : ℕ) :
    shunt b d i (m+n) y = shunt b d i m (shunt b d (i+m) n y) := by
  induction m generalizing i with
  | zero => simp [shunt]
  | succ m ih => rw [Nat.succ_add,shunt,shunt,ih]; simp [Nat.add_comm,Nat.add_left_comm]

/-- Energy on a finite chain with a prescribed final load. -/
def cost (b : ℕ → ℝ) (d : ℝ) (i : ℕ) : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, y, u => y*(u i)^2
  | n+1, y, u => d*(u i)^2+b i*(u i-u (i+1))^2+cost b d (i+1) n y u

theorem lower (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) {d y : ℝ} (hd : 0 < d) (hy : 0 < y)
    (i n : ℕ) (u : ℕ → ℝ) : shunt b d i n y*(u i)^2 ≤ cost b d i n y u := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shunt,cost]
    have p := shunt_pos b hb hd hy (i+1) n
    have square := split (hb i) p (u i) (u (i+1))
    have nn := mul_nonneg (add_pos (hb i) p).le (sq_nonneg (u (i+1)-b i*u i/(b i+shunt b d (i+1) n y)))
    linarith [ih (i+1)]

end EndpointNetwork
