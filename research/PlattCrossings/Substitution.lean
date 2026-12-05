import TreeLevels

/-! The substitution on consecutive block states and exact Fibonacci level sizes. -/

namespace Platt

def expand (s : ℕ) : List ℕ := if s = 1 then [1, 0] else [1]

noncomputable def word (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => word m n ++ [step (m + n)]

theorem word_append (m n h : ℕ) : word m (n + h) = word m n ++ word (m + n) h := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    rw [Nat.add_succ, word, ih, word]
    simp [List.append_assoc, Nat.add_assoc]

theorem word_length (m n : ℕ) : (word m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih]

theorem expand_single {m : ℕ} (hm : 0 < m) :
    expand (step m) = word (B m) (1 + step m) := by
  have hs := step_le m
  by_cases he : step m = 1
  · obtain ⟨_, h0⟩ := extra_fiber he
    simp [expand, he, word, step_B hm, h0]
  · have h0 : step m = 0 := by omega
    simp [expand, h0, word, step_B hm]

theorem expand_word {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (word m n).flatMap expand = word (B m) (B (m + n) - B m) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hle := B_strict.monotone (show m ≤ m + n by omega)
    have hgap := B_gap (m + n)
    have he : B (m + (n + 1)) - B m = (B (m + n) - B m) + (1 + step (m + n)) := by
      rw [← Nat.add_assoc]
      omega
    rw [word, List.flatMap_append, List.flatMap_singleton, ih, expand_single (by omega), he,
      word_append (B m) (B (m + n) - B m) (1 + step (m + n)), Nat.add_sub_of_le hle]

noncomputable def levelWord (d : ℕ) : List ℕ := word (start d) (start (d + 1) - start d)

@[simp] theorem initial_word : levelWord 0 = [0] := by simp [levelWord, start, word]

theorem level_substitution (d : ℕ) : levelWord (d + 1) = (levelWord d).flatMap expand := by
  have hle := (start_strict (Nat.lt_succ_self d)).le
  have hp : 0 < start d := by have := start_ge d; omega
  unfold levelWord
  rw [expand_word hp, Nat.add_sub_of_le hle]
  rfl

theorem expand_counts (w : List ℕ) :
    (w.flatMap expand).length = w.length + w.count 1 ∧
    (w.flatMap expand).count 1 = w.length := by
  induction w with
  | nil => simp
  | cons s rest ih =>
    rcases eq_or_ne s 1 with he | he
    · subst s
      simp [List.flatMap_cons, expand, ih.1, ih.2]
      omega
    · simp [List.flatMap_cons, expand, he, ih.1, ih.2]
      omega

theorem level_counts (d : ℕ) :
    (levelWord d).length = Nat.fib (d + 1) ∧ (levelWord d).count 1 = Nat.fib d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [level_substitution]
    obtain ⟨h1, h2⟩ := expand_counts (levelWord d)
    rw [ih.1, ih.2] at h1
    rw [ih.1] at h2
    refine ⟨?_, h2⟩
    change _ = Nat.fib (d + 2)
    rw [Nat.fib_add_two, Nat.add_comm (Nat.fib d)]
    exact h1

theorem level_width (d : ℕ) : start (d + 1) - start d = Nat.fib (d + 1) := by
  simpa [levelWord, word_length] using (level_counts d).1

theorem level_start_fibonacci (d : ℕ) : start d = 1 + Nat.fib (d + 2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hw := level_width d
    have hs := start_strict (show d < d + 1 by omega)
    have hf : Nat.fib (d + 1 + 2) = Nat.fib (d + 1) + Nat.fib (d + 2) := Nat.fib_add_two
    change start (d + 1) = 1 + Nat.fib (d + 1 + 2)
    omega

end Platt
