import BackwardSteps

/-! The least and greatest unit-lag preimages and the ranks of all branching blocks. -/

namespace NestedPlatt
open Function

def upper (d m : ℕ) := m + (F d)^[d] m
def lower (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => upper d m + 1

@[simp] theorem lower_zero (d : ℕ) : lower d 0 = 0 := rfl
@[simp] theorem lower_one (d : ℕ) : lower d 1 = 1 := by simp [lower, upper]
@[simp] theorem lower_two (d : ℕ) : lower d 2 = 3 := by simp [lower, upper]

theorem upper_adjunction (d q m : ℕ) : F d q ≤ m ↔ q ≤ upper d m := by
  unfold upper
  cases q with
  | zero => simp
  | succ q =>
    have h := F_sum d q
    rw [iterate_succ_apply] at h
    obtain ⟨hl, hu⟩ := F_adjacent d q
    change F d (q + 1) ≤ m ↔ _
    constructor
    · intro hm
      have := ((F_mono d).iterate d) (hl.trans hm)
      omega
    · intro hm
      by_contra! hn
      have hle : m ≤ F d q := by omega
      have := ((F_mono d).iterate d) hle
      omega

theorem lower_adjunction (d m q : ℕ) : lower d m ≤ q ↔ m ≤ F d q := by
  cases m with
  | zero => simp
  | succ m =>
    change upper d m + 1 ≤ q ↔ m + 1 ≤ F d q
    have h := upper_adjunction d q m
    omega

theorem lower_strict (d : ℕ) : StrictMono (lower d) := by
  apply strictMono_nat_of_lt_succ
  intro m
  cases m with
  | zero => simp
  | succ m =>
    have h : (F d)^[d] m ≤ (F d)^[d] (m + 1) := (F_mono d).iterate d (by omega)
    change m + (F d)^[d] m + 1 < m + 1 + (F d)^[d] (m + 1) + 1
    omega

theorem fiber (d q m : ℕ) : F d q = m ↔ lower d m ≤ q ∧ q < lower d (m + 1) := by
  have h1 := lower_adjunction d m q
  have h2 := lower_adjunction d (m + 1) q
  omega

@[simp] theorem F_lower (d m : ℕ) : F d (lower d m) = m :=
  (fiber d _ _).2 ⟨le_rfl, lower_strict d (Nat.lt_succ_self _)⟩

theorem lower_iter_adjunction (d j t q : ℕ) :
    (lower d)^[j] t ≤ q ↔ t ≤ (F d)^[j] q := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', lower_adjunction, ih, iterate_succ_apply]

@[simp] theorem F_lower_iter (d j t : ℕ) :
    (F d)^[j] ((lower d)^[j] t) = t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply (F d), iterate_succ_apply' (lower d), F_lower, ih]

@[simp] theorem lower_iter_one (d j : ℕ) : (lower d)^[j] 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [iterate_succ_apply, lower_one] using ih

theorem lower_iter_pos (d j : ℕ) {t : ℕ} (ht : 0 < t) : 0 < (lower d)^[j] t := by
  have h := (lower_strict d).monotone.iterate j (show 1 ≤ t from ht)
  rwa [lower_iter_one] at h

theorem slope_rank (d j : ℕ) {q : ℕ} (hq : 0 < q) :
    slope d j q = 1 ↔ ∃ t, 0 < t ∧ q = (lower d)^[j] t := by
  have hinc := iter_increment d j hq
  have hs := slope_le d j q
  constructor
  · intro hi
    let t := (F d)^[j] q
    have hle := (lower_iter_adjunction d j t q).2 le_rfl
    have hlt : ¬ (lower d)^[j] t ≤ q - 1 := by
      rw [lower_iter_adjunction]
      dsimp [t]
      omega
    exact ⟨t, by dsimp [t]; omega, by omega⟩
  · rintro ⟨t, ht, he⟩
    have htq : (F d)^[j] q = t := by rw [he, F_lower_iter]
    have hlt : (F d)^[j] (q - 1) < t := by
      by_contra! hn
      have := (lower_iter_adjunction d j t (q - 1)).2 hn
      omega
    omega

theorem delta_lower (d : ℕ) {m : ℕ} (hm : 0 < m) : delta d (lower d m) = 1 := by
  have hq : 0 < lower d m := by simpa using lower_strict d hm
  simpa using (slope_rank d 1 hq).2 ⟨m, hm, rfl⟩

theorem lower_gap (d : ℕ) {m : ℕ} (hm : 0 < m) :
    lower d (m + 1) = lower d m + 1 + slope d d m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := iter_increment d d (q := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  simp only [lower, upper]
  omega

theorem flat_child {d m : ℕ} (hm : 0 < m) (hb : slope d d m = 1) :
    F d (lower d m + 1) = m ∧ delta d (lower d m + 1) = 0 := by
  have h := lower_gap d hm
  have he := (fiber d (lower d m + 1) m).2 ⟨by omega, by omega⟩
  exact ⟨he, by simp [delta, he]⟩

theorem lower_above (d : ℕ) {m : ℕ} (hm : 2 ≤ m) : m < lower d m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := (F_mono d).iterate d (show 1 ≤ n by omega)
  rw [F_iter_one] at h
  change n + 1 < n + (F d)^[d] n + 1
  omega

end NestedPlatt
