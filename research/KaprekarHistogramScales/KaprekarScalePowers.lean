import KaprekarScaleInterior

/-! Classification by a power cutoff on the translated occupancy sets. -/
namespace KaprekarScalePowers

theorem cutoff {m L a p q f : ℕ} (hL : 0 < L) (wide : L ^ (a * q) < m)
    (lower : (m / L + 1) ^ a ≤ f) (upper : f ≤ m ^ a) :
    f ^ q ≤ m ^ p ↔ a * q ≤ p := by
  have hm : 0 < m := Nat.zero_lt_of_lt wide
  constructor
  · intro small
    by_contra! large
    have upperProduct : (m / L + 1) ^ (a * q) ≤ m ^ p := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left lower q).trans small
    have rounded := Nat.pow_lt_pow_left (Nat.lt_mul_div_succ m hL) (show a * q ≠ 0 by omega)
    rw [mul_pow] at rounded
    have next : m ^ (p + 1) ≤ m ^ (a * q) := Nat.pow_le_pow_right hm large
    have strict : L ^ (a * q) * m ^ p < m * m ^ p := Nat.mul_lt_mul_of_pos_right wide (Nat.pow_pos hm)
    have bound := Nat.mul_le_mul_left (L ^ (a * q)) upperProduct
    rw [pow_succ,Nat.mul_comm (m ^ p) m] at next
    exact (not_lt_of_ge next) ((rounded.trans_le bound).trans strict)
  · intro h
    have bound := Nat.pow_le_pow_left upper q
    rw [←pow_mul] at bound
    exact bound.trans (Nat.pow_le_pow_right hm h)

end KaprekarScalePowers
