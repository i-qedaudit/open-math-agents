import NestedRecurrence

/-! Backward differences of iterates and their product rule. -/

namespace NestedPlatt
open Function

def delta (d q : ℕ) := F d q - F d (q - 1)

def slope (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, q => slope d j q * delta d ((F d)^[j] q)

@[simp] theorem delta_zero (d : ℕ) : delta d 0 = 0 := by simp [delta]

theorem delta_le (d q : ℕ) : delta d q ≤ 1 := by
  cases q with
  | zero => simp
  | succ q =>
    have hu := (F_adjacent d q).2
    simp only [delta, Nat.add_sub_cancel]
    omega

theorem F_increment (d q : ℕ) : F d q = F d (q - 1) + delta d q := by
  have h := F_mono d (Nat.sub_le q 1)
  unfold delta
  omega

@[simp] theorem slope_zero (d q : ℕ) : slope d 0 q = 1 := rfl
@[simp] theorem slope_one (d q : ℕ) : slope d 1 q = delta d q := by simp [slope]

@[simp] theorem slope_origin (d j : ℕ) : slope d (j + 1) 0 = 0 := by simp [slope]

theorem slope_le (d j q : ℕ) : slope d j q ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    change slope d j q * delta d ((F d)^[j] q) ≤ 1
    simpa using Nat.mul_le_mul ih (delta_le d ((F d)^[j] q))

theorem iter_increment (d j : ℕ) {q : ℕ} (hq : 0 < q) :
    (F d)^[j] q = (F d)^[j] (q - 1) + slope d j q := by
  induction j with
  | zero => simp [Nat.sub_add_cancel hq]
  | succ j ih =>
    have hs := slope_le d j q
    change (F d)^[j + 1] q = (F d)^[j + 1] (q - 1) +
      slope d j q * delta d ((F d)^[j] q)
    rw [iterate_succ_apply', iterate_succ_apply']
    by_cases he : slope d j q = 0
    · simp [he] at ih ⊢
      rw [ih]
    · have h1 : slope d j q = 1 := by omega
      have heq : (F d)^[j] q - 1 = (F d)^[j] (q - 1) := by omega
      have h := F_increment d ((F d)^[j] q)
      rw [heq] at h
      simpa only [h1, Nat.one_mul] using h

theorem slope_add (d i j q : ℕ) :
    slope d (i + j) q = slope d i q * slope d j ((F d)^[i] q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, slope, slope, ih, Nat.mul_assoc]
    rw [Nat.add_comm i j, Function.iterate_add_apply]

theorem slope_first (d j q : ℕ) :
    slope d (j + 1) q = delta d q * slope d j (F d q) := by
  simpa [Nat.add_comm 1 j] using slope_add d 1 j q

theorem complementary_steps (d q : ℕ) :
    delta d (q + 1) + slope d (d + 1) q = 1 := by
  cases q with
  | zero => simp [delta]
  | succ q =>
    have hu := iter_increment d (d + 1) (q := q + 1) (by omega)
    have hd := F_increment d (q + 2)
    simp only [Nat.add_sub_cancel] at hu
    change F d (q + 2) = F d (q + 2 - 1) + delta d (q + 2) at hd
    rw [show q + 2 - 1 = q + 1 by omega] at hd
    have h1 := F_sum d q
    have h2 := F_sum d (q + 1)
    change F d (q + 2) + (F d)^[d + 1] (q + 1) = q + 2 at h2
    change delta d (q + 2) + slope d (d + 1) (q + 1) = 1
    omega

end NestedPlatt
