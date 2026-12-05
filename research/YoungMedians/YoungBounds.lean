import Mathlib

/-! Numeric constants and elementary crossing obstructions for Young's medians. -/

namespace YoungBounds

def auxiliary : Finset ℕ := (Finset.Icc 19 227).filter Nat.Prime

set_option maxRecDepth 20000 in
theorem auxiliary_card : auxiliary.card = 42 := by decide

set_option maxRecDepth 20000 in
theorem auxiliary_product : 32768 ^ 18 < ∏ p ∈ auxiliary, p := by decide
theorem auxiliary_range {p : ℕ} (h : p ∈ auxiliary) :
    p.Prime ∧ 18 < p ∧ p ≤ 227 := by
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp h
  exact ⟨hp, (Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩

/-- The endpoint exponents in a determinant monomial occupy at most four unit
coordinates. Its extra edge-step exponent has absolute value at most two. -/
theorem difference_norm {ι : Type*} [Fintype ι] (a b : ι → ℤ) (s t : ℤ)
    (ha : ∑ i, a i ^ 2 ≤ 4) (hb : ∑ i, b i ^ 2 ≤ 4)
    (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    (∑ i, (a i - b i) ^ 2) + (s - t) ^ 2 ≤ 32 := by
  have h : ∑ i, (a i - b i) ^ 2 ≤ ∑ i, (2 * (a i ^ 2) + 2 * (b i ^ 2)) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (a i + b i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp hs
  obtain ⟨h₃, h₄⟩ := abs_le.mp ht
  have h₅ : 0 ≤ (4 - (s - t)) * (4 + (s - t)) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

theorem hadamard_constant {r d : ℕ} (hr : r ≤ 6) (hdet : d ^ 2 ≤ 32 ^ r) :
    d ≤ 32768 := by
  have h : (32 : ℕ) ^ r ≤ 32 ^ 6 := Nat.pow_le_pow_right (by decide) hr
  norm_num at h
  nlinarith

theorem gram_five_bound {d : ℕ} (h : d ^ 2 * 840522240 ≤ 460 ^ 5 * 72) :
    d ≤ 1328 := by
  by_contra! hn
  have hl : (1329 : ℕ) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hn 2
  norm_num at h hl
  omega

theorem gram_six_bound {d : ℕ} (h : d ^ 2 * 840522240 ≤ 460 ^ 6) :
    d ≤ 3357 := by
  by_contra! hn
  have hl : (3358 : ℕ) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hn 2
  norm_num at h hl
  omega

/-- Whether endpoints c,d lie on opposite sides of the open boundary arc a,b. -/
def alternates (a b c d : ℕ) : Prop :=
  ((min a b < c ∧ c < max a b) ∧ ¬(min a b < d ∧ d < max a b)) ∨
  (¬(min a b < c ∧ c < max a b) ∧ (min a b < d ∧ d < max a b))

instance (a b c d : ℕ) : Decidable (alternates a b c d) := by
  unfold alternates
  infer_instance

/-- Two interlacing equilateral triples have alternating boundary ranks.
A reverse pairing cannot make all three segments cross. -/
def reverseEndpoint (offset index : Fin 3) : ℕ :=
  2 * ((offset.val + 3 - index.val) % 3) + 1

theorem reverse_equilateral_obstruction (offset : Fin 3) :
    ¬(alternates 0 (reverseEndpoint offset 0) 2 (reverseEndpoint offset 1) ∧
      alternates 0 (reverseEndpoint offset 0) 4 (reverseEndpoint offset 2) ∧
      alternates 2 (reverseEndpoint offset 1) 4 (reverseEndpoint offset 2)) := by
  fin_cases offset <;> decide

/-- The parallelogram parameter for a line to a reflected and dilated point. -/
theorem reflected_line_equation {K : Type*} [Field K] (x y r t : K) :
    (1+r) * y * ((1-t)*x+t*(r*x)) + (r-1) * x * ((1-t)*y+t*(-r*y)) =
      2*r*x*y := by ring

end YoungBounds
