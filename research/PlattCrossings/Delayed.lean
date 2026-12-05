import GoldenBlocks

/-! Existence, uniqueness, and the block formula for Platt's arbitrary-lag recursion. -/

namespace Platt

def HasDelay (k : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ n < k, a n = 0) ∧ ∀ n, a (n + k) = n + k - a (a n)

noncomputable def parent (k n : ℕ) : ℕ :=
  k * G (n / k) + n % k * step (n / k)

theorem parent_block {k q r : ℕ} (hr : r < k) :
    parent k (k * q + r) = k * G q + r * step q := by
  have hk : 0 < k := by omega
  have hd : (k * q + r) / k = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : (k * q + r) % k = r := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  simp only [parent, hd, hm]

theorem offset_le (r q : ℕ) : r * step q ≤ r := by
  simpa using Nat.mul_le_mul_left r (step_le q)

theorem parent_le (k n : ℕ) : parent k n ≤ n := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left k (G_le_self (n / k)))
    (offset_le (n % k) (n / k))
  simpa only [parent, Nat.div_add_mod] using h

theorem parent_sum {k : ℕ} (hk : 0 < k) (n : ℕ) :
    parent k (n + k) + parent k (parent k n) = n + k := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ n = k * q + r :=
    ⟨n / k, n % k, Nat.mod_lt _ hk, (Nat.div_add_mod n k).symm⟩
  have hs : r * step q < k := lt_of_le_of_lt (offset_le r q) hr
  rw [show k * q + r + k = k * (q + 1) + r by ring,
    parent_block hr, parent_block hr, parent_block hs]
  calc
    k * G (q + 1) + r * step (q + 1) + (k * G (G q) + r * step q * step (G q)) =
        k * (G (q + 1) + G (G q)) + r * (step (q + 1) + step q * step (G q)) := by ring
    _ = k * (q + 1) + r := by rw [G_identity, step_identity, Nat.mul_one]

theorem parent_hasDelay {k : ℕ} (hk : 0 < k) : HasDelay k (parent k) := by
  constructor
  · intro n hn
    simp [parent, Nat.div_eq_of_lt hn]
  · intro n
    have h := parent_sum hk n
    omega

theorem delay_unique {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) :
    a = parent k := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · rw [ha.1 n hn, (parent_hasDelay hk).1 n hn]
    · let m := n - k
      have hm : m + k = n := by dsimp [m]; omega
      have hm' : m < n := by omega
      have h1 := ih m hm'
      have h2 := ih (parent k m) (lt_of_le_of_lt (parent_le k m) hm')
      have h3 := ha.2 m
      have h4 := (parent_hasDelay hk).2 m
      rw [h1, h2, hm] at h3
      rw [hm] at h4
      exact h3.trans h4.symm

theorem delay_block {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    {q r : ℕ} (hr : r < k) : a (k * q + r) = k * G q + r * step q := by
  rw [delay_unique hk ha, parent_block hr]

theorem existsUnique_delay {k : ℕ} (hk : 0 < k) : ∃! a : ℕ → ℕ, HasDelay k a :=
  ⟨parent k, parent_hasDelay hk, fun _ ha => delay_unique hk ha⟩

end Platt
