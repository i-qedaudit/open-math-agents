import TreeLevels
import Mathlib.SetTheory.Cardinal.Finite

/-! Count actual ordered inversions in a finite prefix by an explicit bijection. -/

namespace Platt
open scoped goldenRatio

noncomputable def completed (N : ℕ) : ℕ := ⌊(N : ℝ) / φ ^ 2⌋₊

theorem low_block_cutoff {t : ℕ} (ht : 0 < t) (N : ℕ) :
    B (B t) + 1 < N ↔ t ≤ completed N := by
  have hp : 0 < φ ^ 2 := pow_pos Real.goldenRatio_pos _
  have hid : ⌊(t : ℝ) * φ ^ 2⌋₊ = B t + t := by
    rw [Real.goldenRatio_sq, mul_add, mul_one, Nat.floor_add_natCast (by positivity [Real.goldenRatio_pos])]
    rfl
  rw [B_iterate ht, ← hid, Nat.floor_lt (by positivity [Real.goldenRatio_pos]),
    completed, Nat.le_floor_iff (by positivity [Real.goldenRatio_pos]), le_div_iff₀ hp]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h ?_⟩
  rw [Real.goldenRatio_sq, mul_add, mul_one]
  exact ((Real.goldenRatio_irrational.natCast_mul ht.ne').add_natCast t).ne_nat N

def CrossingPrefix (a : ℕ → ℕ) (k N : ℕ) :=
  {z : ℕ × ℕ // Crosses a z.1 z.2 ∧ z.2 < k * N}

/-- Index a crossing by its Beatty rank, its positive offset and its constant-block offset. -/
noncomputable def prefixPair {k N : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    (u : Fin (completed N) × Fin (k - 1) × Fin k) : CrossingPrefix a k N := by
  let t : ℕ := u.1.val + 1
  let r : ℕ := u.2.1.val + 1
  let h : ℕ := u.2.2.val
  have ht : 0 < t := Nat.succ_pos _
  have hr : r < k := by have := u.2.1.isLt; dsimp [r]; omega
  have hh : h < k := u.2.2.isLt
  have hq := (low_block_cutoff ht N).2 u.1.isLt
  refine ⟨(k * B (B t) + r, k * (B (B t) + 1) + h), ?_, ?_⟩
  · exact (crossing_iff hk ha _ _).2 ⟨t, r, h, ht, Nat.succ_pos _, hr, hh, rfl, rfl⟩
  · simpa using before_block (h := 0) hh hq

theorem prefixPair_bijective {k N : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) :
    Function.Bijective (prefixPair (N := N) hk ha) := by
  constructor
  · rintro ⟨t, r, h⟩ ⟨u, s, f⟩ he
    have h1 := congrArg (fun z : CrossingPrefix a k N => z.val.1) he
    have h2 := congrArg (fun z : CrossingPrefix a k N => z.val.2) he
    change k * B (B (t.val + 1)) + (r.val + 1) = k * B (B (u.val + 1)) + (s.val + 1) at h1
    change k * (B (B (t.val + 1)) + 1) + h.val = k * (B (B (u.val + 1)) + 1) + f.val at h2
    have hr : r.val + 1 < k := by have := r.isLt; omega
    have hs : s.val + 1 < k := by have := s.isLt; omega
    obtain ⟨heq, hrs⟩ := first_block_unique hr hs h1
    have htu := B_strict.injective (B_strict.injective heq)
    have hhf := (first_block_unique h.isLt f.isLt h2).2
    have ht' : t = u := Fin.ext (Nat.add_right_cancel htu)
    have hr' : r = s := Fin.ext (Nat.add_right_cancel hrs)
    exact Prod.ext ht' (Prod.ext hr' (Fin.ext hhf))
  · rintro ⟨⟨i, j⟩, hc, hjN⟩
    change Crosses a i j at hc
    change j < k * N at hjN
    obtain ⟨t, r, h, ht, hrp, hr, hh, hi, hj⟩ := (crossing_iff hk ha i j).1 hc
    have hq : B (B t) + 1 < N := by
      by_contra! hn
      have := Nat.mul_le_mul_left k hn
      omega
    have htN := (low_block_cutoff ht N).1 hq
    let u : Fin (completed N) := ⟨t - 1, by omega⟩
    let s : Fin (k - 1) := ⟨r - 1, by omega⟩
    let f : Fin k := ⟨h, hh⟩
    refine ⟨(u, s, f), Subtype.ext ?_⟩
    change (k * B (B (t - 1 + 1)) + (r - 1 + 1), k * (B (B (t - 1 + 1)) + 1) + h) = (i, j)
    rw [Nat.sub_add_cancel ht, Nat.sub_add_cancel hrp, hi, hj]

theorem prefix_count {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (N : ℕ) :
    Nat.card (CrossingPrefix a k N) = k * (k - 1) * completed N := by
  let equiv := Equiv.ofBijective _ (prefixPair_bijective (N := N) hk ha)
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_fin]
  ring

end Platt
