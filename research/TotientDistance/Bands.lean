import BandNecessity

open Finset

namespace TotientGap

private theorem isolated_minimum {n q : ℕ} (hq : q.Prime) (hqdiv : q ∣ n)
    (hn : 2 ≤ n) (hw : weight q ≤ n)
    (hfar : ∀ d, 1 < d → d ∣ n → d ≠ q → 2*n ≤ weight d) : Band q n := by
  have hupper := gap_le hq.one_lt hqdiv (by omega)
  rw [Nat.dist_eq_sub_of_le_right hw] at hupper
  have hlower : n-weight q ≤ gap n := le_gap hn (by
    intro d hd hdiv
    by_cases h : d = q
    · rw [h, Nat.dist_eq_sub_of_le_right hw]
    · have hh := hfar d hd hdiv h
      unfold Nat.dist
      omega)
  refine ⟨hn, ?_⟩
  rw [← weight_prime hq]
  omega

theorem band_of_far_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hfar : 2*q ≤ r-1) : Band q (q*r) := by
  have hq₂ := hq.two_le
  have hr₂ := hr.two_le
  have hn : 2 ≤ q*r := by nlinarith
  apply isolated_minimum hq (dvd_mul_right ..) hn
  · rw [weight_prime hq]
    exact Nat.mul_le_mul_left q (by omega)
  · intro d hd hdiv hne
    rw [Nat.mul_comm q r] at hdiv
    rcases split_divisor hr hdiv with h | h
    · calc
        2*(q*r) = r*(2*q) := by ring
        _ ≤ r*(r-1) := Nat.mul_le_mul_left _ hfar
        _ = weight r := (weight_prime hr).symm
        _ ≤ weight d := weight_mono_dvd h (by omega)
    · rcases (Nat.dvd_prime hq).mp h with h | h <;> omega

theorem odd_prime_cube {q : ℕ} (hq : q.Prime) (ho : 3 ≤ q) : Band q (q^3) := by
  have hn : 2 ≤ q^3 := by nlinarith [Nat.pow_le_pow_left ho 3]
  apply isolated_minimum hq (dvd_pow_self q (by decide : 3 ≠ 0)) hn
  · rw [weight_prime hq]
    calc
      _ ≤ q*q := Nat.mul_le_mul_left _ (by omega)
      _ ≤ q^3 := by nlinarith [Nat.mul_le_mul_left (q*q) (by omega : 1 ≤ q)]
  · intro d hd hdiv hne
    have hsq : q^2 ∣ d := by
      have hdmem := Nat.mem_divisors.mpr ⟨hdiv, show q^3 ≠ 0 by positivity⟩
      obtain ⟨j,hj,rfl⟩ := (Nat.mem_divisors_prime_pow hq 3).mp hdmem
      interval_cases j <;> simp_all [pow_succ]
    calc
      _ ≤ q^3*(q-1) := by
        rw [Nat.mul_comm (q^3)]
        exact Nat.mul_le_mul_right _ (by omega)
      _ = weight (q^2) := by rw [weight, Nat.totient_prime_pow hq (by decide)]; ring
      _ ≤ _ := weight_mono_dvd hsq (by omega)

/-- A cube of a prime is never that prime times another prime. -/
theorem cube_not_prime_partner {q : ℕ} (hq : q.Prime) :
    ¬ ∃ r, r.Prime ∧ q^3 = q*r := by
  rintro ⟨r,hr,he⟩
  have h : q*q = r := Nat.eq_of_mul_eq_mul_left hq.pos (by nlinarith)
  have hqr : q ∣ r := h ▸ dvd_mul_left q q
  have he' := ((Nat.dvd_prime hr).mp hqr).resolve_left hq.ne_one
  have := hq.one_lt
  nlinarith

theorem threshold_le_cube (q : ℕ) : q*(q*(q-1)) ≤ q^3 := by
  calc
    _ ≤ q*(q*q) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left q (by omega))
    _ = q^3 := by ring

/-- Colmant's Conjecture 1.18, with both directions of the eventual classification. -/
theorem beyond_cube {q n : ℕ} (hq : q.Prime) (hn : q^3 < n) :
    Band q n ↔ ∃ r, r.Prime ∧ n = q*r := by
  constructor
  · intro hb
    exact (large_band_shape hq hb ((threshold_le_cube q).trans_lt hn)).resolve_right
      (by omega)
  · rintro ⟨r,hr,rfl⟩
    have hq₂ := hq.two_le
    have hqr : q^2 < r := Nat.lt_of_mul_lt_mul_left (by nlinarith : q*q^2 < q*r)
    apply band_of_far_prime hq hr
    nlinarith [Nat.mul_le_mul_left q hq₂, Nat.sub_add_cancel hr.one_le]

/-- In the shorter remaining strip the odd prime cube is isolated among the exceptions. -/
theorem above_shorter_cutoff {q n : ℕ} (hq : q.Prime) (ho : 3 ≤ q)
    (hn : q*(q*(q-1)) < n) :
    Band q n ↔ (∃ r, r.Prime ∧ n = q*r) ∨ n = q^3 := by
  constructor
  · exact fun hb => large_band_shape hq hb hn
  · rintro (⟨r,hr,rfl⟩ | rfl)
    · have hm := Nat.lt_of_mul_lt_mul_left hn
      apply band_of_far_prime hq hr
      have := Nat.mul_le_mul_left q (by omega : 2 ≤ q-1)
      omega
    · exact odd_prime_cube hq ho

def exceptions (q : ℕ) : Set ℕ :=
  {n | Band q n ∧ ¬∃ r, r.Prime ∧ n = q*r}

theorem exceptions_contained {q : ℕ} (hq : q.Prime) :
    exceptions q ⊆ Set.Icc 2 (q^3) := by
  intro n h
  exact ⟨h.1.1, le_of_not_gt (fun hgt => h.2 ((beyond_cube hq hgt).mp h.1))⟩

theorem exceptions_finite {q : ℕ} (hq : q.Prime) : (exceptions q).Finite :=
  (Set.finite_Icc ..).subset (exceptions_contained hq)

theorem largest_exception {q : ℕ} (hq : q.Prime) (ho : 3 ≤ q) :
    IsGreatest (exceptions q) (q^3) :=
  ⟨⟨odd_prime_cube hq ho, cube_not_prime_partner hq⟩, fun _ h => ((exceptions_contained hq) h).2⟩

theorem exceptions_two : exceptions 2 = {2} := by
  ext n
  constructor
  · intro h
    have hh := exceptions_contained Nat.prime_two h
    change 2 ≤ n ∧ n ≤ 2^3 at hh
    have hsmall : ∀ j : Fin 9, Band 2 j.val → j.val = 2 ∨ j.val = 4 := by decide
    rcases hsmall ⟨n,by omega⟩ h.1 with he | he
    · exact he
    · exact False.elim (h.2 ⟨2, Nat.prime_two, he⟩)
  · intro h
    change n = 2 at h
    subst n
    refine ⟨by decide, ?_⟩
    rintro ⟨r,hr,he⟩
    have := hr.two_le
    omega

end TotientGap
