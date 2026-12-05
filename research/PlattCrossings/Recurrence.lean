import Examples

/-! A direct executable definition of the nested recurrence, independent of the floor formula. -/

namespace Platt

def recAux (k : ℕ) (hk : 0 < k) (n : ℕ) : {v : ℕ // v ≤ n} :=
  if h : n < k then
    ⟨0, Nat.zero_le _⟩
  else
    have hfirst : n - k < n := by omega
    let x := recAux k hk (n - k)
    have hsecond : x.val < n := x.property.trans_lt hfirst
    let y := recAux k hk x.val
    ⟨n - y.val, Nat.sub_le _ _⟩
termination_by n

def sequence {k : ℕ} (hk : 0 < k) (n : ℕ) : ℕ := (recAux k hk n).val

theorem sequence_hasDelay {k : ℕ} (hk : 0 < k) : HasDelay k (sequence hk) := by
  constructor
  · intro n hn
    unfold sequence
    rw [recAux, dif_pos hn]
  · intro n
    unfold sequence
    conv_lhs => rw [recAux]
    simp only [dif_neg (show ¬ n + k < k by omega)]
    rw [show n + k - k = n by omega]

theorem sequence_crossings {k : ℕ} (hk : 0 < k) (i j : ℕ) :
    Crosses (sequence hk) i j ↔ ∃ t r h, 0 < t ∧ 0 < r ∧ r < k ∧ h < k ∧
      i = k * (B t + t - 1) + r ∧ j = k * (B t + t) + h ∧
      sequence hk i = k * B t + r ∧ sequence hk j = k * B t :=
  beatty_crossings hk (sequence_hasDelay hk) i j

theorem sequence_seven :
    let a := sequence (k := 2) (by decide)
    1 + 2 * B 2 = 7 ∧ a 7 = 5 ∧ ∀ j, ¬ Crosses a 7 j ∧ ¬ Crosses a j 7 :=
  seven_counterexample (sequence_hasDelay _)

end Platt
