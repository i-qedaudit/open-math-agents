import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-! The two Beatty staircases and the identities needed by the delayed recursion. -/

namespace Platt
open scoped goldenRatio

noncomputable def B (t : ℕ) : ℕ := ⌊(t : ℝ) * φ⌋₊
noncomputable def G (q : ℕ) : ℕ := ⌊((q : ℝ) + 1) / φ⌋₊
noncomputable def step (q : ℕ) : ℕ := G q - G (q - 1)

@[simp] theorem B_zero : B 0 = 0 := by simp [B]

@[simp] theorem G_zero : G 0 = 0 := by
  unfold G
  rw [Nat.floor_eq_iff (by positivity [Real.goldenRatio_pos])]
  simp only [Nat.cast_zero, zero_add]
  exact ⟨by positivity [Real.goldenRatio_pos],
    (div_lt_iff₀ Real.goldenRatio_pos).2 (by simpa using Real.one_lt_goldenRatio)⟩

@[simp] theorem step_zero : step 0 = 0 := by simp [step]

theorem beatty_le_iff (t q : ℕ) : B t ≤ q ↔ t ≤ G q := by
  unfold B G
  rw [← Nat.lt_succ_iff, Nat.floor_lt (by positivity [Real.goldenRatio_pos]),
    Nat.le_floor_iff (by positivity [Real.goldenRatio_pos]), le_div_iff₀ Real.goldenRatio_pos]
  push_cast
  constructor
  · exact le_of_lt
  · intro h
    apply lt_of_le_of_ne h
    by_cases ht : t = 0
    · subst t
      simp
      positivity
    · simpa using (Real.goldenRatio_irrational.natCast_mul ht).ne_nat (q + 1)

theorem G_mono : Monotone G := by
  intro i j hij
  exact (beatty_le_iff _ _).1 (((beatty_le_iff _ _).2 le_rfl).trans hij)

theorem B_succ (m : ℕ) : B (m + 1) = m + 1 + G m := by
  have hφ : φ = 1 / φ + 1 := by
    rw [one_div, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have h : ((m + 1 : ℕ) : ℝ) * φ = ((m : ℝ) + 1) / φ + ((m + 1 : ℕ) : ℝ) := by
    conv_lhs => rw [hφ]
    push_cast
    ring
  unfold B G
  rw [h, Nat.floor_add_natCast (by positivity [Real.goldenRatio_pos])]
  omega

theorem B_strict : StrictMono B := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => simp [B_succ]
  | succ n =>
    have h : G n ≤ G (n + 1) := G_mono (by omega)
    rw [B_succ (n + 1), B_succ n]
    omega

theorem fiber (q m : ℕ) :
    G q = m ↔ B m ≤ q ∧ q < B (m + 1) := by
  rw [beatty_le_iff, ← not_le, beatty_le_iff]
  omega

@[simp] theorem G_B (m : ℕ) : G (B m) = m :=
  (fiber _ _).2 ⟨le_rfl, B_strict (Nat.lt_succ_self _)⟩

theorem G_le_self (q : ℕ) : G q ≤ q := by
  unfold G
  rw [← Nat.lt_succ_iff, Nat.floor_lt (by positivity [Real.goldenRatio_pos]),
    div_lt_iff₀ Real.goldenRatio_pos]
  push_cast
  nlinarith [Real.one_lt_goldenRatio, (Nat.cast_nonneg q : 0 ≤ (q : ℝ))]

theorem G_succ_le (q : ℕ) : G (q + 1) ≤ G q + 1 := by
  have h := (fiber q (G q)).1 rfl
  have h' := (fiber (q + 1) (G (q + 1))).1 rfl
  by_contra! hn
  have hx := B_strict hn
  omega

theorem G_step (q : ℕ) : G (q + 1) = G q + step (q + 1) := by
  have h : G q ≤ G (q + 1) := G_mono (by omega)
  simp only [step, Nat.add_sub_cancel]
  omega

theorem step_le (q : ℕ) : step q ≤ 1 := by
  cases q with
  | zero => simp
  | succ q =>
    have h := G_step q
    have h' := G_succ_le q
    omega

theorem B_gap (m : ℕ) : B (m + 1) = B m + 1 + step m := by
  cases m with
  | zero => simp [B_succ]
  | succ m =>
    rw [B_succ (m + 1), B_succ m, G_step m]
    omega

theorem step_eq_one_iff (q : ℕ) : step q = 1 ↔ ∃ t, 0 < t ∧ q = B t := by
  cases q with
  | zero =>
    simp only [step_zero, Nat.zero_ne_one, false_iff, not_exists, not_and]
    intro t ht
    have := B_strict ht
    simpa using this.ne
  | succ q =>
    have h := G_step q
    have hs := step_le (q + 1)
    have hf := (fiber q (G q)).1 rfl
    constructor
    · intro hd
      refine ⟨G q + 1, by omega, ?_⟩
      have hb := (beatty_le_iff (G q + 1) (q + 1)).2 (by omega)
      omega
    · rintro ⟨t, ht, he⟩
      have htq : G (q + 1) = t := by rw [he, G_B]
      have hlt : G q < t := by
        by_contra! hn
        have := (beatty_le_iff t q).2 hn
        omega
      omega

theorem step_B {m : ℕ} (hm : 0 < m) : step (B m) = 1 :=
  (step_eq_one_iff _).2 ⟨m, hm, rfl⟩

theorem extra_fiber {m : ℕ} (hm : step m = 1) :
    G (B m + 1) = m ∧ step (B m + 1) = 0 := by
  have hg := B_gap m
  have h := (fiber (B m + 1) m).2 ⟨by omega, by omega⟩
  have hs := G_step (B m)
  rw [G_B, h] at hs
  exact ⟨h, by omega⟩

theorem B_iterate {t : ℕ} (ht : 0 < t) : B (B t) + 1 = B t + t := by
  have hp : 0 < B t := by simpa using B_strict ht
  have h1 := B_succ (B t - 1)
  have h2 := G_step (B t - 1)
  rw [Nat.sub_add_cancel hp] at h1 h2
  rw [G_B, step_B ht] at h2
  omega

theorem G_identity (q : ℕ) : G (q + 1) + G (G q) = q + 1 := by
  have hf := (fiber q (G q)).1 rfl
  have hg := B_gap (G q)
  have hs := step_le (G q)
  have hb := B_succ (G q)
  by_cases he : q + 1 = B (G q + 1)
  · rw [he, G_B]
    omega
  · have h := (fiber (q + 1) (G q)).2 ⟨by omega, by omega⟩
    omega

theorem step_identity (q : ℕ) : step (q + 1) + step q * step (G q) = 1 := by
  cases q with
  | zero =>
    have h := G_identity 0
    have h' := G_step 0
    simp at h h' ⊢
    omega
  | succ q =>
    have h1 := G_identity q
    have h2 := G_identity (q + 1)
    have h3 := G_step q
    have h4 := G_step (q + 1)
    have h5 := step_le (q + 1)
    by_cases he : step (q + 1) = 0
    · have hx : G (q + 1) = G q := by omega
      rw [hx] at h2
      rw [he, Nat.zero_mul, Nat.add_zero]
      omega
    · have hd : step (q + 1) = 1 := by omega
      have hx : G (q + 1) = G q + 1 := by omega
      have h6 := G_step (G q)
      rw [hx] at h2 ⊢
      rw [hd, Nat.one_mul]
      omega

end Platt
