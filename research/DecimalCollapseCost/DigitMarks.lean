import Mathlib

/-!
# Decimal columns and carries

A mark in column `e` represents one copy of `10 ^ e`. A carry moves ten
marks in a column into one mark in the next column.
-/

namespace DecimalCollapse

abbrev Marks := Multiset ℕ

def shift (a : ℕ) (s : Marks) : Marks := s.map (a + ·)

def value (s : Marks) : ℕ := (s.map (10 ^ ·)).sum

def marks : List ℕ → Marks
  | [] => 0
  | d :: ds => Multiset.replicate d 0 + shift 1 (marks ds)

def columns (x : ℕ) : Marks := marks (Nat.digits 10 x)

@[simp] theorem value_zero : value 0 = 0 := by simp [value]

@[simp] theorem value_cons (e : ℕ) (s : Marks) :
    value (e ::ₘ s) = 10 ^ e + value s := by simp [value]

@[simp] theorem value_add (s t : Marks) : value (s + t) = value s + value t := by
  simp [value, Multiset.map_add]

@[simp] theorem value_replicate (n e : ℕ) :
    value (Multiset.replicate n e) = n * 10 ^ e := by simp [value]

theorem value_shift (a : ℕ) (s : Marks) : value (shift a s) = 10 ^ a * value s := by
  induction s using Multiset.induction_on with
  | empty => simp [shift]
  | cons e s ih => simpa [shift, pow_add, mul_add] using ih

@[simp] theorem value_marks (ds : List ℕ) : value (marks ds) = Nat.ofDigits 10 ds := by
  induction ds with
  | nil => simp [marks, Nat.ofDigits]
  | cons d ds ih => simp [marks, value_shift, ih, Nat.ofDigits]

@[simp] theorem value_columns (x : ℕ) : value (columns x) = x := by
  simp [columns, Nat.ofDigits_digits]

@[simp] theorem card_shift (a : ℕ) (s : Marks) : (shift a s).card = s.card := by
  simp [shift]

@[simp] theorem shift_zero_marks (a : ℕ) : shift a 0 = 0 := by simp [shift]

@[simp] theorem shift_cons (a e : ℕ) (s : Marks) :
    shift a (e ::ₘ s) = (a + e) ::ₘ shift a s := by simp [shift]

@[simp] theorem shift_add (a : ℕ) (s t : Marks) :
    shift a (s + t) = shift a s + shift a t := Multiset.map_add _ _ _

theorem shift_shift (a b : ℕ) (s : Marks) :
    shift a (shift b s) = shift (a + b) s := by simp [shift, Nat.add_assoc]

@[simp] theorem shift_by_zero (s : Marks) : shift 0 s = s := by simp [shift]

theorem marks_append (ds es : List ℕ) :
    marks (ds ++ es) = marks ds + shift ds.length (marks es) := by
  induction ds with
  | nil => simp [marks]
  | cons d ds ih => simp [marks, ih, shift_shift, Nat.add_comm 1, add_assoc]

@[simp] theorem marks_zeros (n : ℕ) : marks (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, marks, ih]

private def increment : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | 0, d :: ds => (d + 1) :: ds
  | e + 1, [] => 0 :: increment e []
  | e + 1, d :: ds => d :: increment e ds

private theorem marks_increment (e : ℕ) (ds : List ℕ) :
    marks (increment e ds) = e ::ₘ marks ds := by
  induction e generalizing ds with
  | zero =>
    cases ds <;> simp [increment, marks, Multiset.replicate_succ, Multiset.cons_add]
  | succ e ih =>
    cases ds <;> simp [increment, marks, ih, Multiset.add_cons, Nat.add_comm 1]
    simp [shift, Nat.add_comm 1]

private theorem exists_digits (s : Marks) : ∃ ds : List ℕ, marks ds = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨[], rfl⟩
  | cons e s ih =>
    obtain ⟨ds, rfl⟩ := ih
    exact ⟨increment e ds, marks_increment _ _⟩

private theorem count_shift_succ (s : Marks) (i : ℕ) :
    (shift 1 s).count (i + 1) = s.count i := by
  simpa [shift, Nat.add_comm 1] using
    Multiset.count_map_eq_count' (fun i : ℕ => 1 + i) s (fun _ _ h => Nat.add_left_cancel h) i

private theorem count_shift_zero (s : Marks) : (shift 1 s).count 0 = 0 := by
  apply Multiset.count_eq_zero.mpr
  simp [shift]

private theorem bounded_digits (ds : List ℕ) (h : ∀ e, (marks ds).count e < 10) :
    ∀ d ∈ ds, d < 10 := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := h 0
    have ht (i : ℕ) := h (i+1)
    simp [marks, count_shift_zero] at ha
    simp [marks, count_shift_succ] at ht
    simpa using And.intro ha (ih (fun i => by have := ht i; omega))

theorem columns_of_digits (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    columns (Nat.ofDigits 10 ds) = marks ds := by
  have hd := (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) ds.length).1
    (show ds ∈ {L : List ℕ | L.length = ds.length ∧ ∀ x ∈ L, x < 10} from ⟨rfl, h⟩)
  simpa [columns, Nat.digitsAppend, marks_append] using congrArg marks hd

theorem canonical (s : Marks) (h : ∀ e, s.count e < 10) :
    columns (value s) = s := by
  obtain ⟨ds, rfl⟩ := exists_digits s
  rw [value_marks, columns_of_digits ds (bounded_digits _ h)]

/-- Adding arbitrary marks can only move an individual mark up through carries.
Every one-column carry consumes nine of the available marks. -/
theorem normalize (s : Marks) :
    (columns (value s)).card ≤ s.card ∧
    ∀ e ∈ s, ∃ f ∈ columns (value s), e ≤ f ∧
      9 * (f - e) + (columns (value s)).card ≤ s.card := by
  classical
  by_cases h : ∀ i, s.count i < 10
  · rw [canonical s h]
    exact ⟨le_rfl, fun e he => ⟨e, he, le_rfl, by simp⟩⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨r, hr⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hi)
    obtain rfl : s = Multiset.replicate 10 i + r := hr
    let u : Marks := (i+1) ::ₘ r
    have hv : value u = value (Multiset.replicate 10 i + r) := by
      simp only [u, value_cons, value_add, value_replicate, pow_succ, Nat.mul_comm (10 ^ i)]
    have hc : u.card + 9 = (Multiset.replicate 10 i + r).card := by
      simp [u]
    have hlt : u.card < (Multiset.replicate 10 i + r).card := by omega
    obtain ⟨hn, hm⟩ := normalize u
    rw [← hv]
    refine ⟨by omega, ?_⟩
    intro e he
    rcases Multiset.mem_add.mp he with hr | hr
    · have hei : e = i := (Multiset.mem_replicate.mp hr).2
      subst e
      obtain ⟨f, hf, hef, hcf⟩ := hm (i+1) (by simp [u])
      exact ⟨f, hf, by omega, by omega⟩
    · obtain ⟨f, hf, hef, hcf⟩ := hm e (by simp [u, hr])
      exact ⟨f, hf, hef, by omega⟩
termination_by s.card

end DecimalCollapse
