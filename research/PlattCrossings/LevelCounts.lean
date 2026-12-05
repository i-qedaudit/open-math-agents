import Substitution
import PartialCounts

/-! The number of pairs crossing between two specified levels of the rooted tree. -/

namespace Platt

theorem completed_B (m : ℕ) : completed (B m) + m = B m := by
  cases m with
  | zero => simp [completed]
  | succ m =>
    have he : completed (B (m + 1)) = G m := by
      apply le_antisymm
      · by_contra! hn
        let t := G m + 1
        have ht : 0 < t := Nat.succ_pos _
        have h := (low_block_cutoff ht (B (m + 1))).2 hn
        have h1 : B (B t) < B (m + 1) := by omega
        have h2 := B_strict.lt_iff_lt.1 h1
        have h3 := (beatty_le_iff t m).1 (by omega)
        dsimp [t] at h3
        omega
      · by_cases h0 : G m = 0
        · simp [h0]
        · have ht : 0 < G m := by omega
          have h1 := (beatty_le_iff (G m) m).2 le_rfl
          have h2 := B_strict (show B (G m) < m + 1 by omega)
          have hd1 := (extra_fiber (step_B ht)).2
          have hd2 : step (B (m + 1)) = 1 := step_B (by omega)
          have h3 : B (B (G m)) + 1 ≠ B (m + 1) := by
            intro hh
            rw [hh] at hd1
            omega
          exact (low_block_cutoff ht _).1 (by omega)
    rw [he, B_succ]
    omega

theorem completed_start (d : ℕ) : completed (start d) = Nat.fib d := by
  cases d with
  | zero =>
    change completed 2 = 0
    by_contra! hn
    have h := (low_block_cutoff (t := 1) (by decide) 2).2 (by omega)
    simp at h
  | succ d =>
    have h := completed_B (start d)
    have hw := level_width d
    change completed (B (start d)) = Nat.fib (d + 1)
    change B (start d) - start d = Nat.fib (d + 1) at hw
    omega

def CrossingsIntoLevel (a : ℕ → ℕ) (k d : ℕ) :=
  {z : ℕ × ℕ // Crosses a z.1 z.2 ∧ OnLevel k d z.2}

theorem level_crossing_count {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (d : ℕ) :
    Nat.card (CrossingsIntoLevel a k (d + 1)) = k * (k - 1) * Nat.fib d := by
  let L := start (d + 1)
  let U := start (d + 2)
  have hLU : L ≤ U := (start_strict (show d + 1 < d + 2 by omega)).le
  have hwidth : k * L + k * (U - L) = k * U := by rw [← Nat.mul_add, Nat.add_sub_of_le hLU]
  have iffLevel (j : ℕ) : OnLevel k (d + 1) j ↔ k * L ≤ j ∧ j < k * L + k * (U - L) := by
    change (L ≤ j / k ∧ j / k < U) ↔ _
    rw [Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk, hwidth,
      Nat.mul_comm L k, Nat.mul_comm U k]
  let e : CrossingsIntoLevel a k (d + 1) ≃ CrossingTail a k L (k * (U - L)) :=
    { toFun := fun z => ⟨z.val, z.property.1, (iffLevel _).1 z.property.2⟩
      invFun := fun z => ⟨z.val, z.property.1, (iffLevel _).2 z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp := split_count a k L (k * (U - L))
  rw [hwidth] at hp
  change Nat.card (CrossingPrefix a k U) = _ at hp
  rw [prefix_count hk ha, prefix_count hk ha] at hp
  have hU : completed U = Nat.fib (d + 2) := completed_start _
  have hL : completed L = Nat.fib (d + 1) := completed_start _
  rw [hU, hL, Nat.fib_add_two, Nat.mul_add] at hp
  rw [Nat.card_congr e]
  omega

end Platt
