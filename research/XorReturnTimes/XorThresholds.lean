import XorGray

/-! Last-valuation thresholds give the whole departure profile without tracing the walk. -/
namespace XorThresholds
open XorFlags XorGrayBits XorGray XorReturns Finset

def indices (k r : ℕ) := (range k).filter (fun t => 0 < t ∧ axis t = r)
/-- Greatest positive index below k with binary valuation r, or zero if none exists. -/
def lastIndex (k r : ℕ) := (indices k r).sup id

theorem mem_indices {k r t : ℕ} : t ∈ indices k r ↔ t < k ∧ 0 < t ∧ axis t = r := by
  simp [indices]

theorem occurs_after {k r j : ℕ} : j < lastIndex k r ↔ ∃ t, j < t ∧ t < k ∧ axis t = r := by
  rw [lastIndex, Finset.lt_sup_iff]
  constructor
  · rintro ⟨t, mem, lt⟩
    have h := mem_indices.mp mem
    exact ⟨t, lt, h.1, h.2.2⟩
  · rintro ⟨t, l, u, eq⟩
    exact ⟨t, mem_indices.mpr ⟨u, Nat.zero_lt_of_lt l, eq⟩, l⟩

theorem axis_iff {t r : ℕ} (pos : 0 < t) : axis t = r ↔ ∃ a, t = 2 ^ r * (2 * a + 1) := by
  constructor
  · intro eq
    obtain ⟨e, o, ⟨a, odd⟩, form⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt pos)
    rw [form, odd, axis_of_odd] at eq
    exact ⟨a, by rw [form, odd, eq]⟩
  · rintro ⟨a, rfl⟩
    exact axis_of_odd _ _

theorem last_explicit (b r : ℕ) : lastIndex (b + 1) r =
    if 2 ^ r ≤ b then b - (b - 2 ^ r)%(2 * 2 ^ r) else 0 := by
  let s := 2 ^ r
  have pos : 0 < s := Nat.two_pow_pos _
  by_cases small : s ≤ b
  · rw [if_pos small]
    let q := (b - s) / (2 * s)
    have decomp := Nat.div_add_mod (b - s) (2 * s)
    have eq : b - (b - s)%(2 * s) = 2 * s * q + s := by dsimp [q]; omega
    have form (a : ℕ) : s * (2 * a + 1) = 2 * s * a + s := by ring
    have low : 2 * s * q + s ≤ b := by omega
    have iz : axis (2 * s * q + s) = r := by rw [← form]; exact axis_of_odd _ _
    change lastIndex (b + 1) r = b - (b - s)%(2 * s)
    rw [eq]
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro t ht
      obtain ⟨bound, p, hit⟩ := mem_indices.mp ht
      obtain ⟨a, e⟩ := (axis_iff p).mp hit
      change t = s * (2 * a + 1) at e
      rw [form] at e
      have aq : a ≤ q := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * s)).mpr
        rw [Nat.mul_comm a]
        omega
      change t ≤ 2 * s * q + s
      rw [e]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ aq) _
    · exact Finset.le_sup (f := id) (mem_indices.mpr ⟨by omega, by omega, iz⟩)
  · rw [if_neg small]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro t ht
    obtain ⟨hi, p, hit⟩ := mem_indices.mp ht
    obtain ⟨a, e⟩ := (axis_iff p).mp hit
    change t = s * (2 * a + 1) at e
    have le : s ≤ s * (2 * a + 1) := by
      calc s = s * 1 := by simp
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    rw [← e] at le
    exact (small (le.trans (Nat.le_of_lt_succ hi))).elim

/-- Number of suffix levels accepting the Gray support in the coordinate space alone. -/
def width (k z : ℕ) := (insert k ((equivBitIndices (gray z)).image (lastIndex k))).min' (by simp)

theorem lt_width {j k z : ℕ} : j < width k z ↔
    j < k ∧ ∀ r ∈ equivBitIndices (gray z), j < lastIndex k r := by
  simp [width, Finset.lt_min'_iff]

theorem width_bound (k z : ℕ) : width k z ≤ k := by
  by_contra! lt
  exact (Nat.lt_irrefl k) (lt_width.mp lt).1

theorem width_axes {k j n z : ℕ} (eq : k - (n + 1) = j) (h : n + 1 ≤ k) (hj : j < k) :
    equivBitIndices (gray z) ⊆ axes k n ↔ j < width k z := by
  rw [lt_width, and_iff_right hj]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  rw [axes_interval h, eq, occurs_after]

theorem cap_threshold (k x : ℕ) :
    cap k x = max (width k x) (width k (x ^^^ (k - 1))) := by
  have equiv (j : ℕ) : j < cap k x ↔ j < max (width k x) (width k (x ^^^ (k - 1))) := by
    by_cases hj : j < k
    · let n := k - j - 1
      have e : k - j = n + 1 := by dsimp [n]; omega
      have eq : k - (n + 1) = j := by omega
      have h : n + 1 ≤ k := by omega
      rw [lt_cap, active, and_iff_right hj, e, gray_membership h, width_axes eq h hj, width_axes eq h hj, lt_max_iff]
    · have a := cap_le k x
      have b := width_bound k x
      have c := width_bound k (x ^^^ (k - 1))
      omega
  by_contra! ne
  rcases lt_or_gt_of_ne ne with l|g
  · exact (Nat.lt_irrefl _) ((equiv _).mpr l)
  · exact (Nat.lt_irrefl _) ((equiv _).mp g)

theorem return_counts (k x : ℕ) :
    XorWalk.count (stamp k) x = max (width k x) (width k (x ^^^ (k - 1))) := by
  rw [(terminal k).2, cap_threshold]

end XorThresholds
