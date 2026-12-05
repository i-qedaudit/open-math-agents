import Mathlib

/-! Platt's zero-seed recurrence. The argument d denotes one less than the nesting depth. -/

namespace NestedPlatt
open Function

def bounded (d k n : ℕ) : {v : ℕ // v ≤ n} :=
  if n < k then ⟨0, Nat.zero_le _⟩ else
    let prior (x : ℕ) : ℕ := if _hx : x < n then (bounded d k x).val else 0
    ⟨n - prior^[d + 1] (n - k), Nat.sub_le _ _⟩
termination_by n

def seq (d k n : ℕ) : ℕ := (bounded d k n).val

def HasRecurrence (d k : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ n < k, a n = 0) ∧ ∀ n, a (n + k) = n + k - a^[d + 1] n

theorem seq_le (d k n : ℕ) : seq d k n ≤ n := (bounded d k n).property

theorem iter_le_self {f : ℕ → ℕ} (hf : ∀ n, f n ≤ n) (j n : ℕ) : f^[j] n ≤ n := by
  induction j generalizing n with
  | zero => exact le_rfl
  | succ j ih => exact (ih (f n)).trans (hf n)

theorem iter_congr_below {f g : ℕ → ℕ} {bound : ℕ} (hg : ∀ n, g n ≤ n)
    (hfg : ∀ x < bound, f x = g x) (j : ℕ) {n : ℕ} (hn : n < bound) :
    f^[j] n = g^[j] n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, iterate_succ_apply, hfg n hn]
    exact ih ((hg n).trans_lt hn)

theorem seq_hasRecurrence (d : ℕ) {k : ℕ} (hk : 0 < k) : HasRecurrence d k (seq d k) := by
  constructor
  · intro n hn
    unfold seq
    rw [bounded, if_pos hn]
  · intro n
    let prior (x : ℕ) := if x < n + k then seq d k x else 0
    have hi : prior^[d + 1] n = (seq d k)^[d + 1] n :=
      iter_congr_below (seq_le d k) (fun x hx => if_pos hx) _ (by omega)
    unfold seq
    conv_lhs => rw [bounded]
    rw [if_neg (show ¬n + k < k by omega)]
    change n + k - prior^[d + 1] (n + k - k) = _
    rw [show n + k - k = n by omega, hi]
    rfl

theorem seq_sum (d : ℕ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    seq d k (n + k) + (seq d k)^[d + 1] n = n + k := by
  have h := (seq_hasRecurrence d hk).2 n
  have hl := iter_le_self (seq_le d k) (d + 1) n
  omega

theorem recurrence_unique {d k : ℕ} (hk : 0 < k) {a : ℕ → ℕ}
    (ha : HasRecurrence d k a) : a = seq d k := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · rw [ha.1 n hn, (seq_hasRecurrence d hk).1 n hn]
    · let m := n - k
      have he : m + k = n := by dsimp [m]; omega
      have hi := iter_congr_below (seq_le d k) ih (d + 1) (n := m) (by omega)
      have h1 := ha.2 m
      have h2 := (seq_hasRecurrence d hk).2 m
      rw [he, hi] at h1
      rw [he] at h2
      exact h1.trans h2.symm

/-- Unit lag, with total nesting depth d+1. -/
def F (d : ℕ) : ℕ → ℕ := seq d 1

@[simp] theorem F_zero (d : ℕ) : F d 0 = 0 := (seq_hasRecurrence d (k := 1) (by decide)).1 0 (by decide)

theorem F_le (d n : ℕ) : F d n ≤ n := seq_le d 1 n

@[simp] theorem F_iter_zero (d j : ℕ) : (F d)^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [iterate_succ_apply, F_zero] using ih

theorem F_sum (d n : ℕ) : F d (n + 1) + (F d)^[d + 1] n = n + 1 := seq_sum d (by decide) n

@[simp] theorem F_one (d : ℕ) : F d 1 = 1 := by simpa using F_sum d 0

@[simp] theorem F_iter_one (d j : ℕ) : (F d)^[j] 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [iterate_succ_apply, F_one] using ih

def Adjacent (x y : ℕ) : Prop := x ≤ y ∧ y ≤ x + 1

theorem iter_adjacent_local {f : ℕ → ℕ} {bound : ℕ} (hle : ∀ n, f n ≤ n)
    (hs : ∀ n < bound, Adjacent (f n) (f (n + 1))) {u v : ℕ}
    (hu : u < bound) (huv : Adjacent u v) (j : ℕ) : Adjacent (f^[j] u) (f^[j] v) := by
  induction j with
  | zero => exact huv
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hb := (iter_le_self hle j u).trans_lt hu
    rcases eq_or_lt_of_le ih.1 with he | _hlt
    · rw [he]
      exact ⟨le_rfl, Nat.le_succ _⟩
    · have hh := ih.2
      have he : f^[j] v = f^[j] u + 1 := by omega
      rw [he]
      exact hs _ hb

theorem F_adjacent (d n : ℕ) : Adjacent (F d n) (F d (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Adjacent]
    | succ n =>
      have his : ∀ x < n + 1, Adjacent (F d x) (F d (x + 1)) := ih
      obtain ⟨hl, hu⟩ := iter_adjacent_local (F_le d) his (u := n) (v := n + 1)
        (by omega) ⟨by omega, le_rfl⟩ (d + 1)
      have h1 := F_sum d n
      have h2 := F_sum d (n + 1)
      change F d (n + 1) ≤ F d (n + 1 + 1) ∧ F d (n + 1 + 1) ≤ F d (n + 1) + 1
      constructor <;> omega

theorem F_mono (d : ℕ) : Monotone (F d) := monotone_nat_of_le_succ fun n => (F_adjacent d n).1

theorem iter_adjacent (d j n : ℕ) : Adjacent ((F d)^[j] n) ((F d)^[j] (n + 1)) :=
  iter_adjacent_local (F_le d) (bound := n + 1) (fun x _ => F_adjacent d x)
    (by omega) ⟨by omega, le_rfl⟩ j

end NestedPlatt
