import Mathlib

/-! Boomerang fractions. The definitions of `run` and `a` follow Sudharsan Rajendiran's
Left to Solve statement for OEIS A256174. Addition runs are stored in reverse chronological order. -/
namespace BoomerangWalk

abbrev Pair := ℚ × ℚ

def tilt (t : ℚ) (v : Pair) : Pair := (t * v.1 + v.2, v.1)

/-- Apply one swap and one rational shear for each addition run. -/
def state (n : ℕ) : List ℕ → Pair
  | [] => (1, 1)
  | r :: rs => tilt ((r : ℚ) / n) (state n rs)

def readout (v : Pair) := v.1 / v.2
def value (n : ℕ) (rs : List ℕ) := readout (state n rs)

def run (n : ℕ) (w : List Bool) : ℚ :=
  w.foldl (fun x op => if op then x + 1 / (n : ℚ) else x⁻¹) 1

def Positive (rs : List ℕ) := ∀ r ∈ rs, 0 < r

def cost (rs : List ℕ) := rs.sum + (rs.length - 1)

/-- Least length of a returning word whose first operation is addition. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ w : List Bool, w.length = k ∧ w.head? = some true ∧ run n w = 1}

theorem state_ge_one (n : ℕ) (rs : List ℕ) : 1 ≤ (state n rs).1 ∧ 1 ≤ (state n rs).2 := by
  induction rs with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons r rs ih =>
    change 1 ≤ (r : ℚ) / n * (state n rs).1 + (state n rs).2 ∧ 1 ≤ (state n rs).1
    exact ⟨le_add_of_nonneg_of_le (mul_nonneg (by positivity) (by linarith [ih.1])) ih.2, ih.1⟩

theorem value_cons (n r : ℕ) (rs : List ℕ) :
    value n (r :: rs) = (value n rs)⁻¹ + (r : ℚ) / n := by
  have p : (state n rs).1 ≠ 0 := by linarith [(state_ge_one n rs).1]
  simp only [value, state, tilt, readout, inv_div]
  field_simp
  ring

theorem run_append (n : ℕ) (w : List Bool) (b : Bool) : run n (w ++ [b]) =
    if b then run n w + 1 / (n : ℚ) else (run n w)⁻¹ := by simp [run]

def turned (flip : Bool) (x : ℚ) := if flip then x⁻¹ else x

/-- Cancel useless reciprocals and combine successive additions. -/
theorem normalize (n : ℕ) (w : List Bool) : ∃ rs flip,
    Positive rs ∧ (true ∈ w → rs ≠ []) ∧
    run n w = turned flip (value n rs) ∧
    rs.sum + rs.length + flip.toNat ≤ w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], false, by simp [Positive], by simp, by simp [run, turned, value, readout, state], by decide⟩
  | append_singleton w b ih =>
    obtain ⟨rs, flip, pos, ne, eq, bound⟩ := ih
    cases b with
    | false =>
      refine ⟨rs, !flip, pos, by simpa using ne, ?_, ?_⟩
      · rw [run_append, eq]; cases flip <;> simp [turned]
      · cases flip <;> simp_all [Bool.toNat]; omega
    | true =>
      cases flip with
      | true =>
        refine ⟨1 :: rs, false, by simpa [Positive] using pos, by simp, ?_, ?_⟩
        · simp [run_append, eq, turned, value_cons]
        · simp [Bool.toNat] at bound ⊢
          omega
      | false =>
        cases rs with
        | nil =>
          refine ⟨[1], false, by simp [Positive], by simp, ?_, ?_⟩
          · simp [run_append, eq, turned, value, readout, state, tilt, add_comm]
          · simp
        | cons r rs =>
          refine ⟨(r + 1) :: rs, false, ?_, by simp, ?_, ?_⟩
          · intro i hi
            rcases List.mem_cons.mp hi with rfl|h
            · omega
            · exact pos i (List.mem_cons_of_mem _ h)
          · simp only [run_append, if_true, eq, turned, Bool.false_eq_true, if_false, value_cons, Nat.cast_add, Nat.cast_one]
            ring
          · simp [Bool.toNat] at bound ⊢
            omega

theorem lower_word (n : ℕ) {w : List Bool} (head : w.head? = some true) (ret : run n w = 1) :
    ∃ rs, Positive rs ∧ rs ≠ [] ∧ (state n rs).1 = (state n rs).2 ∧ cost rs ≤ w.length := by
  obtain ⟨rs, flip, pos, ne, eq, bound⟩ := normalize n w
  have present : true ∈ w := by
    cases w with
    | nil => simp at head
    | cons x xs => simpa using (List.mem_cons.mpr (Or.inl (by simpa using head.symm) : true = x ∨ true ∈ xs))
  have non := ne present
  have val : value n rs = 1 := by
    cases flip <;> simp_all [turned]
  have p : (state n rs).2 ≠ 0 := by linarith [(state_ge_one n rs).2]
  exact ⟨rs, pos, non, (div_eq_one_iff_eq p).mp val,
    by cases rs <;> simp_all [cost]; omega⟩

def word : List ℕ → List Bool
  | [] => []
  | r :: rs => (word rs ++ (if rs = [] then [] else [false])) ++ List.replicate r true

theorem repeated_add (n r : ℕ) (x : ℚ) :
    (List.replicate r true).foldl (fun y b => if b then y + 1 / (n : ℚ) else y⁻¹) x = x + (r : ℚ) / n := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [if_true, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem word_value (n : ℕ) (rs : List ℕ) : run n (word rs) = value n rs := by
  induction rs with
  | nil => simp [run, word, value, readout, state]
  | cons r rs ih =>
    rw [word, value_cons, run, List.foldl_append, repeated_add]
    cases rs with
    | nil => simp [word, value, readout, state]
    | cons s rs =>
      simp only [List.cons_ne_nil, if_false]
      change (run n (word (s :: rs) ++ [false])) + _ = _
      simp [run_append, ih]

theorem word_length (rs : List ℕ) : (word rs).length = cost rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word]
    cases rs <;> simp_all [cost]; omega

theorem word_head {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ []) : (word rs).head? = some true := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rw [word]
    cases rs with
    | nil =>
      have p := pos r (by simp)
      cases r <;> simp_all [word, List.replicate_succ]
    | cons s xs =>
      have h := ih (fun i hi => pos i (List.mem_cons_of_mem _ hi)) (by simp)
      simp [List.head?_append, h]

theorem upper_word {n : ℕ} {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ [])
    (ret : (state n rs).1 = (state n rs).2) :
    ∃ w, w.length = cost rs ∧ w.head? = some true ∧ run n w = 1 := by
  refine ⟨word rs, word_length _, word_head pos ne, ?_⟩
  rw [word_value, value, readout, ret, div_self]
  linarith [(state_ge_one n rs).2]

end BoomerangWalk
