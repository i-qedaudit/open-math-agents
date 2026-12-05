import SparseIndices

namespace PrimeRatios

private theorem split_indices (lo mid hi : ℕ)  (P : ℕ → Prop) :
    (indices lo hi P).card ≤ (indices lo mid P).card + (indices mid hi P).card := by
  classical
  apply (Finset.card_le_card (t := indices lo mid P ∪ indices mid hi P) ?_).trans
    (Finset.card_union_le _ _)
  intro i hi'
  obtain ⟨hl,hr,hp⟩ := mem_indices.mp hi'
  apply Finset.mem_union.mpr
  by_cases hc : primeAt i < mid
  · left; exact mem_indices.mpr ⟨hl,hc,hp⟩
  · right; exact mem_indices.mpr ⟨by omega,hr,hp⟩

/-- An explicit global bound up to each dyadic sixth-power threshold. -/
theorem total_dyadic (j : ℕ) :
    (indices 0 ((2^j)^6) occurs).card ≤ 3*(2^j)^5 := by
  induction j with
  | zero =>
    classical
    have h := Finset.card_filter_le (s := Finset.range 1)
      (p := fun i => 0 ≤ primeAt i ∧ primeAt i < 1 ∧ occurs i)
    simp only [Finset.card_range] at h
    simpa [indices] using h.trans (by decide : 1 ≤ 3)
  | succ j ih =>
    let B : ℕ := 2^j
    have hb : 0 < B := by dsimp [B]; positivity
    have hsplit := split_indices 0 (B^6) ((2*B)^6) occurs
    have hs := shell B
    have hsmall : (indices (B^6) ((2*B)^6) occurs).card ≤ 64*B^5+1 := by
      apply Nat.le_of_mul_le_mul_right _ hb
      calc (indices (B^6) ((2*B)^6) occurs).card * B ≤ (2*B)^6+B := hs
        _ = (64*B^5+1)*B := by ring
    change (indices 0 (B^6) occurs).card ≤ 3*B^5 at ih
    have hB : 1 ≤ B^5 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hb.ne')
    rw [pow_succ 2 j, Nat.mul_comm (2^j) 2]
    change (indices 0 ((2*B)^6) occurs).card ≤ 3*(2*B)^5
    nlinarith only [hsplit,ih,hsmall,hB]

/-- Fixing the shift gives a square-root bound at dyadic square thresholds. -/
theorem fixed_dyadic (j : ℕ) (k : ℤ) :
    (indices 0 ((k.natAbs+2)*(2^j)^2) (occurs_at k)).card ≤ 5*(k.natAbs+2)*2^j := by
  induction j with
  | zero =>
    classical
    have h := Finset.card_filter_le (s := Finset.range (k.natAbs+2))
      (p := fun i => 0 ≤ primeAt i ∧ primeAt i < k.natAbs+2 ∧ occurs_at k i)
    simp only [Finset.card_range] at h
    simpa [indices] using h.trans (show k.natAbs+2 ≤ 5*(k.natAbs+2) by omega)
  | succ j ih =>
    let B : ℕ := 2^j
    let K := k.natAbs+2
    have hb : 0 < B := by dsimp [B]; positivity
    have hk : 0 < K := by dsimp [K]; omega
    have hsplit := split_indices 0 (K*B^2) (K*(2*B)^2) (occurs_at k)
    have hs := fixed_shell B k
    have hsmall : (indices (K*B^2) (K*(2*B)^2) (occurs_at k)).card ≤ 4*K*B+1 := by
      apply Nat.le_of_mul_le_mul_right _ hb
      calc (indices (K*B^2) (K*(2*B)^2) (occurs_at k)).card * B ≤ K*(2*B)^2+B := hs
        _ = (4*K*B+1)*B := by ring
    change (indices 0 (K*B^2) (occurs_at k)).card ≤ 5*K*B at ih
    have hKB : 1 ≤ K*B := Nat.mul_pos hk hb
    rw [pow_succ 2 j, Nat.mul_comm (2^j) 2]
    change (indices 0 (K*(2*B)^2) (occurs_at k)).card ≤ 5*K*(2*B)
    nlinarith only [hsplit,ih,hsmall,hKB]

end PrimeRatios
