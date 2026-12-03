import A182126Histogram

/-! The unwrapped value 120 never loses an occurrence on reduction modulo the third prime. -/

namespace A182126Wraps
open Finset OeisA182126

private def smallPrime (i : ℕ) : ℕ :=
  #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127][i]?.getD 0

private theorem smallPrime_ok (i : Fin 31) : prime (i.val+1) = smallPrime i := by
  have verified : ∀ j : Fin 31, (smallPrime j).Prime ∧ Nat.count Nat.Prime (smallPrime j) = j.val := by
    decide +kernel
  obtain ⟨hp, hc⟩ := verified i
  have h := (smallPrime i).nth_count hp
  rw [hc] at h
  simpa [prime] using h

theorem preserves_120 {n : ℕ} (hn : 0 < n) (heq : gapProduct n = 120) : a n = 120 := by
  rw [gap_mod hn, heq]
  apply Nat.mod_eq_of_lt
  by_contra! hsmall
  have h31 := smallPrime_ok (30 : Fin 31)
  have hlast : prime 31 = 127 := h31
  have hn28 : n ≤ 28 := by
    by_contra! hn29
    have hle := prime_mono (show 31 ≤ n+2 by omega)
    omega
  obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1,by omega⟩
  let j : Fin 28 := ⟨i, by omega⟩
  have excl : ∀ k : Fin 28, (smallPrime (k.val+2)-smallPrime k) *
      (smallPrime (k.val+2)-smallPrime (k.val+1)) ≠ 120 := by decide +kernel
  apply excl j
  have hp := smallPrime_ok (⟨i,by omega⟩ : Fin 31)
  have hr := smallPrime_ok (⟨i+1,by omega⟩ : Fin 31)
  have hq := smallPrime_ok (⟨i+2,by omega⟩ : Fin 31)
  change (prime ((i+2)+1)-prime (i+1)) * (prime ((i+2)+1)-prime ((i+1)+1)) = 120 at heq
  simpa only [hp,hr,hq] using heq

theorem raw120_le_actual (x : ℕ) : (hits gapProduct x 120).card ≤ countA x 120 := by
  rw [actual_hits]
  apply card_le_card
  intro i hi
  obtain ⟨hr,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hr, preserves_120 (by omega) hg⟩

theorem mode_from_120_margin {x v : ℕ} (hmode : IsMostFrequent x v)
    (margin : ((hits gapProduct x v).card : ℝ) + 4*Real.sqrt (prime (x+2)) <
      ((hits gapProduct x 120).card : ℝ)) : False := by
  have hb := (abs_le.mp (uniform_histogram_error x v)).2
  have hg : ((hits gapProduct x 120).card : ℝ) ≤ countA x 120 := by
    exact_mod_cast raw120_le_actual x
  have hm : (countA x 120 : ℝ) ≤ countA x v := by exact_mod_cast hmode 120
  linarith

end A182126Wraps
