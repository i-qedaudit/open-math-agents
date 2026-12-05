import TotientGap

open Finset

namespace TotientGap

private theorem small_square {q d : ℕ} (hq : q.Prime) (hd : d < q) :
    d^2 < q*(q-1) := by
  have h := hq.two_le
  calc
    d^2 ≤ (q-1)^2 := Nat.pow_le_pow_left (by omega) _
    _ < q*(q-1) := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- Every index in the band is divisible by the prime indexing it. -/
theorem band_divisibility {q n : ℕ} (hq : q.Prime) (hb : Band q n) : q ∣ n := by
  obtain ⟨d,hd,hdn,he⟩ := attained hb.1
  have hEq := hb.2
  have hdv := divisor_dvd_distance hdn
  rw [← he] at hdv
  have hdT : d ∣ q*(q-1) := (show n - gap n = q*(q-1) by omega) ▸ Nat.dvd_sub hdn hdv
  have hlow : q*(q-1) ≤ weight d := by unfold Nat.dist at he; omega
  rcases split_divisor hq hdT with h | h
  · exact h.trans hdn
  · have hq₂ := hq.two_le
    have hlt : d < q := lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)
    exact False.elim ((small_square hq hlt).not_ge (hlow.trans (weight_le_sq d)))

/-- Two complementary divisors cannot both have totient product above the band threshold. -/
private theorem complementary_exclusion {q u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hu' : q*(q-1) < weight u) (hv' : q*(q-1) < weight v) : ¬ Band q (u*v) := by
  intro hb
  have hEq := hb.2
  have no_small (d : ℕ) (hd : 1 < d) (hdvd : d ∣ u*v) (hs : d^2 ≤ u*v) :
      weight d ≤ q*(q-1) := by
    have h := gap_le hd hdvd (by positivity)
    rw [Nat.dist_eq_sub_of_le_right ((weight_le_sq d).trans hs)] at h
    have := (weight_le_sq d).trans hs
    omega
  rcases le_total u v with h | h
  · exact hu'.not_ge (no_small u hu (dvd_mul_right ..)
      (by simpa only [sq] using Nat.mul_le_mul_left u h))
  · exact hv'.not_ge (no_small v hv (dvd_mul_left ..)
      (by simpa only [sq] using Nat.mul_le_mul_right v h))

/-- The r-1 positive residues below r and the additional residue s-1 are coprime to s. -/
theorem totient_lower_of_minFac {r s : ℕ} (hr : 0 < r) (hrs : r < s)
    (hmin : r ≤ s.minFac) : r ≤ s.totient := by
  let U := Finset.Ico 1 r
  have hn : s-1 ∉ U := by simp [U]; omega
  have hs : insert (s-1) U ⊆ (range s).filter (s.Coprime ·) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [mem_filter, mem_range, Nat.coprime_self_sub_right (by omega : 1 ≤ s)]
      exact ⟨by omega, Nat.coprime_one_right _⟩
    · have hh := Finset.mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.coprime_of_lt_minFac (by omega) (hh.2.trans_le hmin)⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn, ← Nat.totient_eq_card_coprime] at hc
  simp only [U, Nat.card_Ico] at hc
  omega

private theorem multiple_weight {q r : ℕ} (hq : q.Prime) (hr : 1 < r) :
    q*(q-1) < weight (q*r) := by
  have hqr : q < q*r := by simpa only [mul_one] using (Nat.mul_lt_mul_left hq.pos).2 hr
  have hφ : q.totient ≤ (q*r).totient := Nat.le_of_dvd
    (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (dvd_mul_right ..))
  rw [← weight_prime hq]
  exact (Nat.mul_lt_mul_of_pos_right hqr (Nat.totient_pos.mpr hq.pos)).trans_le
    (Nat.mul_le_mul_left _ hφ)

theorem cofactor_weight_bound {q r s : ℕ} (hq : q.Prime) (hr : 1 < r) (hs : 1 < s)
    (hb : Band q (q*(r*s))) : weight s ≤ q*(q-1) := by
  by_contra! h
  have hq₂ := hq.two_le
  apply complementary_exclusion (q := q) (u := q*r) (v := s)
    (by nlinarith) hs (multiple_weight hq hr) h
  simpa only [Nat.mul_assoc] using hb

/-- Above the stricter threshold m > q(q−1), the only composite partner is q squared. -/
theorem composite_partner {q m : ℕ} (hq : q.Prime) (hlarge : q*(q-1) < m)
    (hb : Band q (q*m)) (hcomp : ¬m.Prime) : m = q^2 := by
  by_contra hne
  have hq₂ := hq.two_le
  have hT : 1 < q*(q-1) := by
    calc
      1 < q := hq.one_lt
      _ ≤ q*(q-1) := by simpa only [mul_one] using (Nat.mul_le_mul_left q (by omega : 1 ≤ q-1))
  have hm₂ : 2 ≤ m := by omega
  let r := m.minFac
  let s := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hcomp
  have hprod : r*s = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hsdiv : s ∣ m := hprod ▸ dvd_mul_left s r
  have hr₂ := hr.two_le
  have hs₂ : 1 < s := by omega
  have hsw : q*(q-1) < weight s := by
    rcases lt_or_eq_of_le hrs with hlt | heq
    · have hmin : r ≤ s.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        ((Nat.minFac_dvd s).trans hsdiv)
      have hφ := totient_lower_of_minFac hr.pos hlt hmin
      calc
        _ < m := hlarge
        _ = s*r := by rw [mul_comm, hprod]
        _ ≤ _ := Nat.mul_le_mul_left _ hφ
    · have hm : m = r^2 := by rw [← hprod, ← heq, sq]
      have hqr : q < r := by
        by_contra! h
        rcases lt_or_eq_of_le h with h | h
        · exact (small_square hq h).not_ge (hm ▸ hlarge.le)
        · exact hne (h ▸ hm)
      rw [← heq, weight_prime hr]
      exact (Nat.mul_lt_mul_of_pos_right hqr (by omega : 0 < q-1)).trans_le
        (Nat.mul_le_mul_left r (by omega))
  apply complementary_exclusion (q := q) (u := q*r) (v := s) (by nlinarith [hq.pos])
    hs₂ (multiple_weight hq hr.one_lt) hsw
  simpa only [Nat.mul_assoc, hprod] using hb

/-- Beyond q squared times q−1 an index in the band is a prime product or the cube. -/
theorem large_band_shape {q n : ℕ} (hq : q.Prime) (hb : Band q n)
    (hn : q*(q*(q-1)) < n) : (∃ r, r.Prime ∧ n = q*r) ∨ n = q^3 := by
  obtain ⟨m,rfl⟩ := band_divisibility hq hb
  by_cases hm : m.Prime
  · exact Or.inl ⟨m,hm,rfl⟩
  · have he := composite_partner hq (Nat.lt_of_mul_lt_mul_left hn) hb hm
    exact Or.inr (by rw [he]; ring)

end TotientGap
