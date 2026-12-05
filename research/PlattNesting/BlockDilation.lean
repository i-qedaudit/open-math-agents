import BackwardSteps

/-! All iterates of the arbitrary-lag recurrence, with the quotient and offset separated. -/

namespace NestedPlatt
open Function

def dilated (d k n : ℕ) := k * F d (n / k) + n % k * delta d (n / k)

theorem block_quot {k q r : ℕ} (hr : r < k) : (k * q + r) / k = q := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem block_rem {k q r : ℕ} (hr : r < k) : (k * q + r) % k = r := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

theorem dilated_block (d : ℕ) {k q r : ℕ} (hr : r < k) :
    dilated d k (k * q + r) = k * F d q + r * delta d q := by
  rw [dilated, block_quot hr, block_rem hr]

theorem offset_bound (d j r q : ℕ) : r * slope d j q ≤ r := by
  simpa using Nat.mul_le_mul_left r (slope_le d j q)

theorem dilated_iter (d j : ℕ) {k q r : ℕ} (hr : r < k) :
    (dilated d k)^[j] (k * q + r) = k * (F d)^[j] q + r * slope d j q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', ih, dilated_block d ((offset_bound d j r q).trans_lt hr),
      iterate_succ_apply', slope, Nat.mul_assoc]

theorem dilated_hasRecurrence (d : ℕ) {k : ℕ} (hk : 0 < k) :
    HasRecurrence d k (dilated d k) := by
  constructor
  · intro n hn
    simp [dilated, Nat.div_eq_of_lt hn]
  · intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ n = k * q + r :=
      ⟨n / k, n % k, Nat.mod_lt _ hk, (Nat.div_add_mod n k).symm⟩
    have he : k * q + r + k = k * (q + 1) + r := by ring
    rw [he, dilated_block d hr, dilated_iter d (d + 1) hr]
    have hs :
        k * F d (q + 1) + r * delta d (q + 1) +
        (k * (F d)^[d + 1] q + r * slope d (d + 1) q) = k * (q + 1) + r := by
      calc
        _ = k * (F d (q + 1) + (F d)^[d + 1] q) +
            r * (delta d (q + 1) + slope d (d + 1) q) := by ring
        _ = _ := by rw [F_sum, complementary_steps, Nat.mul_one]
    omega

theorem sequence_iterates (d j : ℕ) {k q r : ℕ} (hr : r < k) :
    (seq d k)^[j] (k * q + r) = k * (F d)^[j] q + r * slope d j q := by
  have hk : 0 < k := by omega
  rw [← recurrence_unique hk (dilated_hasRecurrence d hk), dilated_iter d j hr]

theorem sequence_block (d : ℕ) {k q r : ℕ} (hr : r < k) :
    seq d k (k * q + r) = k * F d q + r * delta d q := by
  simpa using sequence_iterates d 1 (q := q) hr

theorem seq_index (d : ℕ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    seq d k n / k = F d (n / k) := by
  rw [← recurrence_unique hk (dilated_hasRecurrence d hk)]
  have h : n % k * delta d (n / k) ≤ n % k := by
    simpa using Nat.mul_le_mul_left (n % k) (delta_le d (n / k))
  exact block_quot (h.trans_lt (Nat.mod_lt n hk))

end NestedPlatt
