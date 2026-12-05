import PrefixCounts

/-! Exact prefix counts at an arbitrary child label. -/

namespace Platt

def CrossingBelow (a : ℕ → ℕ) (n : ℕ) :=
  {z : ℕ × ℕ // Crosses a z.1 z.2 ∧ z.2 < n}

def CrossingTail (a : ℕ → ℕ) (k N h : ℕ) :=
  {z : ℕ × ℕ // Crosses a z.1 z.2 ∧ k * N ≤ z.2 ∧ z.2 < k * N + h}

instance below_finite (a : ℕ → ℕ) (n : ℕ) : Finite (CrossingBelow a n) := by
  let f (z : CrossingBelow a n) : Fin n × Fin n :=
    (⟨z.val.1, z.property.1.1.trans z.property.2⟩, ⟨z.val.2, z.property.2⟩)
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (Prod.ext (congrArg (fun z : Fin n × Fin n => z.1.val) he)
    (congrArg (fun z : Fin n × Fin n => z.2.val) he))

instance tail_finite (a : ℕ → ℕ) (k N h : ℕ) : Finite (CrossingTail a k N h) := by
  let f (z : CrossingTail a k N h) : CrossingBelow a (k * N + h) :=
    ⟨z.val, z.property.1, z.property.2.2⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext
    (congrArg (fun z : CrossingBelow a (k * N + h) => z.val) he))

theorem split_count (a : ℕ → ℕ) (k N h : ℕ) :
    Nat.card (CrossingBelow a (k * N + h)) =
      Nat.card (CrossingPrefix a k N) + Nat.card (CrossingTail a k N h) := by
  let join : CrossingPrefix a k N ⊕ CrossingTail a k N h → CrossingBelow a (k * N + h)
    | .inl z => ⟨z.val, z.property.1, by have := z.property.2; omega⟩
    | .inr z => ⟨z.val, z.property.1, z.property.2.2⟩
  have inj : Function.Injective join := by
    rintro (x | x) (y | y) he
    all_goals have he' := congrArg Subtype.val he
    · exact congrArg Sum.inl (Subtype.ext he')
    · change x.val = y.val at he'
      have hl := x.property.2
      have hu := y.property.2.1
      rw [he'] at hl
      omega
    · change x.val = y.val at he'
      have hl := x.property.2.1
      have hu := y.property.2
      rw [he'] at hl
      omega
    · exact congrArg Sum.inr (Subtype.ext he')
  have surj : Function.Surjective join := by
    intro z
    by_cases ht : z.val.2 < k * N
    · exact ⟨.inl ⟨z.val, z.property.1, ht⟩, rfl⟩
    · exact ⟨.inr ⟨z.val, z.property.1, by omega, z.property.2⟩, rfl⟩
  let : Finite (CrossingPrefix a k N) := below_finite a (k * N)
  rw [← Nat.card_congr (Equiv.ofBijective join ⟨inj, surj⟩), Nat.card_sum]

theorem completed_mono : Monotone completed := by
  intro x y h
  by_cases h0 : completed x = 0
  · simp [h0]
  · have ht : 0 < completed x := by omega
    exact (low_block_cutoff ht y).1 (((low_block_cutoff ht x).2 le_rfl).trans_le h)

theorem completed_step (N : ℕ) : completed (N + 1) - completed N ≤ 1 := by
  by_contra! hh
  let u := completed N + 1
  have hu : 0 < u := Nat.succ_pos _
  have h1 : ¬ B (B u) + 1 < N := by rw [low_block_cutoff hu]; dsimp [u]; omega
  have h2 : B (B (u + 1)) + 1 < N + 1 := (low_block_cutoff (Nat.succ_pos u) _).2 (by dsimp [u]; omega)
  have h3 := B_strict (B_strict (show u < u + 1 by omega))
  omega

theorem new_rank_iff (N : ℕ) : completed N < completed (N + 1) ↔
    ∃ t, 0 < t ∧ N = B (B t) + 1 := by
  constructor
  · intro hc
    let t := completed (N + 1)
    have ht : 0 < t := by dsimp [t]; omega
    have h1 := (low_block_cutoff ht (N + 1)).2 le_rfl
    have h2 : ¬ B (B t) + 1 < N := by rw [low_block_cutoff ht]; dsimp [t]; omega
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    have h1 := (low_block_cutoff ht (B (B t) + 1 + 1)).1 (Nat.lt_succ_self _)
    have h2 : ¬ t ≤ completed (B (B t) + 1) := by rw [← low_block_cutoff ht]; omega
    omega

theorem tail_count_active {a : ℕ → ℕ} {k t h : ℕ} (hk : 0 < k) (ha : HasDelay k a)
    (ht : 0 < t) (hh : h ≤ k) :
    Nat.card (CrossingTail a k (B (B t) + 1) h) = (k - 1) * h := by
  let q := B (B t)
  let pack (u : Fin (k - 1) × Fin h) : CrossingTail a k (q + 1) h :=
    ⟨(k * q + (u.1.val + 1), k * (q + 1) + u.2.val),
      (crossing_iff hk ha _ _).2 ⟨t, u.1.val + 1, u.2.val, ht, Nat.succ_pos _,
        by have := u.1.isLt; omega, u.2.isLt.trans_le hh, rfl, rfl⟩,
      Nat.le_add_right _ _, Nat.add_lt_add_left u.2.isLt _⟩
  have inj : Function.Injective pack := by
    intro x y he
    have h1 := congrArg (fun z : CrossingTail a k (q + 1) h => z.val.1) he
    have h2 := congrArg (fun z : CrossingTail a k (q + 1) h => z.val.2) he
    change k * q + (x.1.val + 1) = k * q + (y.1.val + 1) at h1
    change k * (q + 1) + x.2.val = k * (q + 1) + y.2.val at h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have surj : Function.Surjective pack := by
    rintro ⟨⟨i, j⟩, hc, hl, hu⟩
    change k * (q + 1) ≤ j at hl
    change j < k * (q + 1) + h at hu
    let offset := j - k * (q + 1)
    have hf : offset < h := by dsimp [offset]; omega
    have hj : j = k * (q + 1) + offset := by dsimp [offset]; omega
    change Crosses a i j at hc
    rw [hj] at hc
    obtain ⟨r, hrp, hr, hi⟩ := (left_partners ha ht (hf.trans_le hh) i).1 hc
    refine ⟨(⟨r - 1, by omega⟩, ⟨offset, hf⟩), Subtype.ext ?_⟩
    change (k * q + (r - 1 + 1), k * (q + 1) + offset) = (i, j)
    rw [Nat.sub_add_cancel hrp, hj]
    exact Prod.ext hi.symm rfl
  rw [← Nat.card_congr (Equiv.ofBijective pack ⟨inj, surj⟩), Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem tail_count {k N h : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (hh : h ≤ k) :
    Nat.card (CrossingTail a k N h) = (k - 1) * h * (completed (N + 1) - completed N) := by
  have hm := completed_mono (show N ≤ N + 1 by omega)
  have hs := completed_step N
  by_cases hnew : completed N < completed (N + 1)
  · obtain ⟨t, ht, he⟩ := (new_rank_iff N).1 hnew
    have hj : completed (N + 1) - completed N = 1 := by omega
    rw [hj, Nat.mul_one, he, tail_count_active hk ha ht hh]
  · have hempty : IsEmpty (CrossingTail a k N h) := by
      constructor
      rintro ⟨⟨i, j⟩, hc, hl, hu⟩
      change k * N ≤ j at hl
      change j < k * N + h at hu
      obtain ⟨t, _, f, ht, _, _, hf, _, hj⟩ := (crossing_iff hk ha i j).1 hc
      let e := j - k * N
      have he : e < k := by dsimp [e]; omega
      have he' : k * N + e = k * (B (B t) + 1) + f := by dsimp [e]; omega
      have hN := (first_block_unique he hf he').1
      exact hnew ((new_rank_iff N).2 ⟨t, ht, hN⟩)
    have hj : completed (N + 1) - completed N = 0 := by omega
    simp [hj]

theorem arbitrary_prefix_count {k N h : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a)
    (hh : h ≤ k) :
    Nat.card (CrossingBelow a (k * N + h)) =
      k * (k - 1) * completed N + (k - 1) * h * (completed (N + 1) - completed N) := by
  rw [split_count, prefix_count hk ha, tail_count hk ha hh]

end Platt
