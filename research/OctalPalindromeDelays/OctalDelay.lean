import OMAStatements.S_oeis_a306599

/-! Repeating separated copies of a finite digit trajectory preserves all its palindrome times. -/

namespace OctalDelay

open OMA.S_oeis_a306599

/-- A first visit, including time zero. -/
def FirstHit (n t : ℕ) : Prop :=
  IsOctalPalindrome (step^[t] n) ∧ ∀ j < t, ¬ IsOctalPalindrome (step^[j] n)

/-- The digit word consisting of r+1 copies of d separated by g zero digits. -/
private def blocks (d : List ℕ) (g : ℕ) : ℕ → List ℕ
  | 0 => d
  | r + 1 => d ++ List.replicate g 0 ++ blocks d g r

/-- 1 + B + ... + B^r. -/
def factor (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => 1 + B * factor B r

private theorem blocks_snoc (d : List ℕ) (g r : ℕ) :
    blocks d g (r+1) = blocks d g r ++ List.replicate g 0 ++ d := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (d ++ List.replicate g 0) ++ blocks d g (r+1) =
      ((d ++ List.replicate g 0) ++ blocks d g r) ++ List.replicate g 0 ++ d
    rw [ih]
    simp [List.append_assoc]

private theorem reverse_blocks (d : List ℕ) (g r : ℕ) :
    (blocks d g r).reverse = blocks d.reverse g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [blocks, List.reverse_append, List.reverse_append, List.reverse_replicate, ih, blocks_snoc]
    simp [List.append_assoc]

private theorem blocks_take (d : List ℕ) (g r : ℕ) :
    (blocks d g r).take d.length = d := by
  cases r with
  | zero => simp [blocks]
  | succ r => simp [blocks, List.append_assoc]

private theorem factor_pos (B r : ℕ) : 0 < factor B r := by
  cases r <;> simp [factor]

private theorem copied_digits (n w r : ℕ) (hn : 0 < n) (hw : (Nat.digits 8 n).length ≤ w) :
    Nat.digits 8 (factor (8^w) r * n) =
      blocks (Nat.digits 8 n) (w - (Nat.digits 8 n).length) r := by
  induction r with
  | zero => simp [factor, blocks]
  | succ r ih =>
    have ha := Nat.digits_append_zeroes_append_digits (b := 8)
      (k := w - (Nat.digits 8 n).length) (n := n) (m := factor (8^w) r * n)
      (by decide) (Nat.mul_pos (factor_pos _ _) hn)
    rw [Nat.add_sub_of_le hw, ih] at ha
    rw [blocks, ha, factor]
    congr 1
    ring

private theorem value_blocks (d : List ℕ) (g r : ℕ) :
    Nat.ofDigits 8 (blocks d g r) = factor (8^(d.length + g)) r * Nat.ofDigits 8 d := by
  induction r with
  | zero => simp [blocks, factor]
  | succ r ih =>
    rw [blocks, Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero, ih]
    simp only [List.length_append, List.length_replicate, factor]
    ring

theorem step_copy (n w r : ℕ) (hn : 0 < n) (hw : (Nat.digits 8 n).length ≤ w) :
    step (factor (8^w) r * n) = factor (8^w) r * step n := by
  unfold step
  rw [copied_digits n w r hn hw, reverse_blocks, value_blocks, List.length_reverse,
    Nat.add_sub_of_le hw, Nat.mul_add]

theorem palindrome_copy (n w r : ℕ) (hn : 0 < n) (hw : (Nat.digits 8 n).length ≤ w) :
    IsOctalPalindrome (factor (8^w) r * n) ↔ IsOctalPalindrome n := by
  unfold IsOctalPalindrome
  rw [copied_digits n w r hn hw, reverse_blocks]
  constructor
  · intro h
    have h' := congrArg (List.take (Nat.digits 8 n).length) h
    rw [blocks_take, ← List.length_reverse (as := Nat.digits 8 n), blocks_take] at h'
    exact h'
  · intro h
    rw [h]

theorem iterate_mono (n : ℕ) : Monotone (fun t : ℕ => step^[t] n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [Function.iterate_succ_apply']
  exact Nat.le_add_right _ _

theorem first_hit_copy (n t w r : ℕ) (hn : 0 < n) (hw : (Nat.digits 8 (step^[t] n)).length ≤ w)
    (ht : FirstHit n t) : FirstHit (factor (8^w) r * n) t := by
  have positive (j : ℕ) : 0 < step^[j] n :=
    lt_of_lt_of_le hn (iterate_mono n (Nat.zero_le j))
  have fits (j : ℕ) (hj : j ≤ t) : (Nat.digits 8 (step^[j] n)).length ≤ w :=
    le_trans (Nat.le_length_digits_le 8 _ _ (iterate_mono n hj)) hw
  have orbit (j : ℕ) (hj : j ≤ t) :
      step^[j] (factor (8^w) r * n) = factor (8^w) r * step^[j] n := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact step_copy _ w r (positive j) (fits j (by omega))
  obtain ⟨atEnd, before⟩ := ht
  constructor
  · rw [orbit t le_rfl, palindrome_copy _ _ _ (positive t) (fits t le_rfl)]
    exact atEnd
  · intro j hj
    rw [orbit j (by omega), palindrome_copy _ _ _ (positive j) (fits j (by omega))]
    exact before j hj

end OctalDelay
