import CollapseCover

/-!
# Integers requiring arbitrarily many plus signs

For a budget `m`, take `q = 2^m + 1` and place a one in each of the columns
`0, q, ..., (q-1)*q`. Distinct ones require distinct centers in the covering
of the initial columns.
-/

namespace DecimalCollapse

open OMA.S_oeis_a293929

def spaced (q : ℕ) : Finset ℕ := (Finset.range q).image (· * q)

def witness (m : ℕ) : ℕ := value (spaced (2^m+1)).val

private theorem spaced_card {q : ℕ} (hq : 0 < q) : (spaced q).card = q := by
  rw [spaced, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel hq h),
    Finset.card_range]

theorem columns_spaced (q : ℕ) : columns (value (spaced q).val) = (spaced q).val :=
  canonical _ (fun e => (Multiset.nodup_iff_count_le_one.mp (spaced q).nodup e).trans_lt (by decide))

/-- If there are more widely spaced ones than possible centers, the input is hard. -/
theorem spaced_hard {m q : ℕ} (hmq : 2^m < q) : ¬ CollapsesWith (value (spaced q).val) m := by
  intro h
  have hq : 0 < q := (Nat.zero_le _).trans_lt hmq
  obtain ⟨C, hC, hc⟩ := collapse_cover h
  change ∀ e ∈ columns (value (spaced q).val), ∃ c ∈ C, e ≤ c ∧
    9 * (c-e) ≤ (columns (value (spaced q).val)).card at hc
  rw [columns_spaced] at hc
  have hs : Finset.range q ⊆ C.image (· / q) := by
    intro i hi
    have hm : i*q ∈ (spaced q).val := by
      change i*q ∈ (Finset.range q).image (· * q)
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨c, hcm, hle, hdist⟩ := hc (i*q) hm
    change 9 * (c-i*q) ≤ (spaced q).card at hdist
    rw [spaced_card hq] at hdist
    refine Finset.mem_image.mpr ⟨c, hcm, ?_⟩
    apply Nat.div_eq_of_lt_le
    · simpa [Nat.mul_comm] using hle
    · rw [Nat.succ_mul]
      omega
  have hle := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  exact (Nat.not_le_of_lt hmq) (hle.trans hC)

/-- An explicit witness defeats every fixed sign budget in the source model. -/
theorem witness_hard (m : ℕ) : ¬ CollapsesWith (witness m) m :=
  spaced_hard (Nat.lt_succ_self _)

private theorem marks_mod_nine (s : Marks) : value s % 9 = s.card % 9 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    have hp : 10^e % 9 = 1 := by simp [Nat.pow_mod]
    simp only [value_cons, Multiset.card_cons]
    omega

/-- Every residue modulo nine occurs among the inputs that defeat any given budget. -/
theorem all_residues_hard (m r : ℕ) (hr : r < 9) :
    ∃ x, x % 9 = r ∧ ¬ CollapsesWith x m := by
  let q := 9*(2^m+1)+r
  have hq : 2^m < q := by dsimp [q]; omega
  refine ⟨value (spaced q).val, ?_, spaced_hard hq⟩
  have hc : (spaced q).val.card = q := spaced_card ((Nat.zero_le _).trans_lt hq)
  rw [marks_mod_nine, hc]
  dsimp [q]
  omega

/-- Every index in the two OEIS conjectures has a nonempty defining set. -/
theorem hard_set_nonempty (n : ℕ) : ∃ x : ℕ, ∀ m < n, ¬ CollapsesWith x m := by
  refine ⟨witness n, ?_⟩
  intro m hm h
  apply witness_hard n
  obtain ⟨r, z, k, hx, hz, hs, hk⟩ := h
  exact ⟨r, z, k, hx, hz, hs, hk.trans hm.le⟩

theorem least_hard (n : ℕ) : ∀ m < n, ¬ CollapsesWith (a n) m :=
  Nat.sInf_mem (hard_set_nonempty n)

theorem a_le_witness (n : ℕ) : a (n+1) ≤ witness n := by
  apply Nat.sInf_le
  intro j hj h
  apply witness_hard n
  obtain ⟨r, z, k, hx, hz, hs, hk⟩ := h
  exact ⟨r, z, k, hx, hz, hs, by omega⟩

end DecimalCollapse
