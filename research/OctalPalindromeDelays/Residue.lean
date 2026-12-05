import OctalDelay

namespace OctalDelay
open OMA.S_oeis_a306599

private theorem factor_mod (B d r : ℕ) (h : B ≡ 1 [MOD d]) :
    factor B r ≡ r+1 [MOD d] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simpa only [factor, one_mul, Nat.add_comm 1] using (Nat.ModEq.refl 1).add (h.mul ih)

private theorem factor_ge (B r : ℕ) (h : 0 < B) : r+1 ≤ factor B r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have := Nat.le_mul_of_pos_left (factor B r) h
    simp only [factor]
    omega

/-- Every realized positive-seed first-hit time occurs on arbitrarily large starts congruent
to any prescribed multiple of the original seed, modulo any odd modulus. -/
theorem first_hit_in_residue (n t d a H : ℕ) (hn : 0 < n) (hd : Odd d)
    (ht : FirstHit n t) :
    ∃ N : ℕ, H < N ∧ N ≡ a*n [MOD d] ∧ FirstHit N t := by
  have hdpos : 0 < d := by obtain ⟨k,hk⟩ := hd; omega
  let L := (Nat.digits 8 (step^[t] n)).length
  let w := d.totient * L
  have hw : L ≤ w := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hdpos)
  have hcop : Nat.Coprime 8 d := (Nat.coprime_two_left.mpr hd).pow_left 3
  have hbase : 8^w ≡ 1 [MOD d] := by
    simpa [w, pow_mul] using (Nat.ModEq.pow L (Nat.ModEq.pow_totient hcop))
  let k := d * (H+1) + a
  have hlarge : H < k := by
    have := Nat.le_mul_of_pos_left (H+1) hdpos
    dsimp [k]
    omega
  have hlen : k-1+1 = k := by omega
  have hk : k ≡ a [MOD d] := by
    show (d*(H+1)+a) % d = a % d
    simp [Nat.add_mod]
  have hfm := factor_mod (8^w) d (k-1) hbase
  rw [hlen] at hfm
  have hf := factor_ge (8^w) (k-1) (by positivity)
  rw [hlen] at hf
  refine ⟨factor (8^w) (k-1) * n, ?_, (hfm.trans hk).mul (Nat.ModEq.refl n),
    first_hit_copy n t w (k-1) hn hw ht⟩
  exact lt_of_lt_of_le hlarge (le_trans hf (Nat.le_mul_of_pos_right _ hn))

theorem bound_on_multiples_iff (d B : ℕ) (hd : Odd d) :
    (∀ n t, d ∣ n → FirstHit n t → t ≤ B) ↔
    (∀ n t, FirstHit n t → t ≤ B) := by
  constructor
  · intro h n t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h 0 t (dvd_zero d) ht
    · obtain ⟨N, -, hm, htN⟩ := first_hit_in_residue n t d 0 0 hn hd ht
      exact h N t (Nat.modEq_zero_iff_dvd.mp (by simpa using hm)) htN
  · intro h n t _ ht
    exact h n t ht

theorem main_iff_first_bound :
    (type_of% @OMA.S_oeis_a306599.main) ↔ ∃ B : ℕ, ∀ n t, FirstHit n t → t ≤ B := by
  classical
  constructor
  · rintro ⟨B, h⟩
    refine ⟨B, ?_⟩
    intro n t ht
    obtain ⟨j, hj, hp⟩ := h n ⟨t, ht.1⟩
    by_contra! hh
    exact ht.2 j (by omega) hp
  · rintro ⟨B, h⟩
    refine ⟨B, ?_⟩
    intro n he
    exact ⟨Nat.find he, h n _ ⟨Nat.find_spec he, fun _ hj => Nat.find_min he hj⟩, Nat.find_spec he⟩

end OctalDelay
