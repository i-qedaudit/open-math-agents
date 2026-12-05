import LevelBoundaries

/-! The ordered list of countdown states in a whole level. -/

namespace NestedPlatt

def expand (d state : ℕ) : List ℕ :=
  if state = 0 then [0, d] else [state - 1]

def word (d m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => word d m n ++ [waitSteps d d (m + n)]

theorem word_append (d m n h : ℕ) :
    word d m (n + h) = word d m n ++ word d (m + n) h := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    rw [Nat.add_succ, word, ih, word]
    simp [List.append_assoc, Nat.add_assoc]

theorem word_length (d m n : ℕ) : (word d m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih]

theorem expand_single (d : ℕ) {m : ℕ} (hm : 0 < m) :
    expand d (waitSteps d d m) = word d (lower d m) (1 + slope d d m) := by
  by_cases he : waitSteps d d m = 0
  · have hb := (wait_zero_iff d d m).1 he
    simp [expand, he, hb, word, wait_first_child d d hm, wait_flat_child hm hb]
  · have hs := slope_le d d m
    have hn : slope d d m ≠ 1 := fun hb => he ((wait_zero_iff d d m).2 hb)
    have h0 : slope d d m = 0 := by omega
    simp [expand, he, h0, word, wait_first_child d d hm]

theorem expand_word (d : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (word d m n).flatMap (expand d) = word d (lower d m) (lower d (m + n) - lower d m) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hle := (lower_strict d).monotone (show m ≤ m + n by omega)
    have hgap := lower_gap d (m := m + n) (by omega)
    have he : lower d (m + (n + 1)) - lower d m =
        (lower d (m + n) - lower d m) + (1 + slope d d (m + n)) := by
      rw [← Nat.add_assoc]
      omega
    rw [word, List.flatMap_append, List.flatMap_singleton, ih, expand_single d (by omega), he,
      word_append d (lower d m) (lower d (m + n) - lower d m) (1 + slope d d (m + n)),
      Nat.add_sub_of_le hle]

def levelWord (d e : ℕ) := word d (start d e) (width d e)

@[simp] theorem initial_word (d : ℕ) : levelWord d 0 = [d] := by
  simp [levelWord, width, word, initial_wait]

theorem level_substitution (d e : ℕ) :
    levelWord d (e + 1) = (levelWord d e).flatMap (expand d) := by
  have hle := (start_strict d (Nat.lt_succ_self e)).le
  have hp : 0 < start d e := by have := start_ge d e; omega
  unfold levelWord width
  rw [expand_word d hp, Nat.add_sub_of_le hle]
  simp only [start_succ]

theorem level_word_length (d e : ℕ) : (levelWord d e).length = width d e := word_length _ _ _

theorem expand_length (d : ℕ) (w : List ℕ) :
    (w.flatMap (expand d)).length = w.length + w.count 0 := by
  induction w with
  | nil => simp
  | cons s rest ih =>
    by_cases he : s = 0
    · subst s
      simp [List.flatMap_cons, expand, ih]
      omega
    · simp [List.flatMap_cons, expand, he, ih]
      omega

theorem branching_blocks_per_level (d e : ℕ) :
    (levelWord d e).count 0 = width d (e + 1) - width d e := by
  have h := expand_length d (levelWord d e)
  rw [← level_substitution, level_word_length, level_word_length] at h
  omega

end NestedPlatt
