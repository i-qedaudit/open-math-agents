import Mathlib

open Finset

namespace TotientGap

/-- The totient product appearing in A396605. -/
def weight (d : ℕ) := d * d.totient

/-- Divisors greater than one, including n when n is at least two. -/
def divisorsAboveOne (n : ℕ) := n.divisors.erase 1

def distances (n : ℕ) := (divisorsAboveOne n).image (fun d => Nat.dist n (weight d))

/-- The least absolute distance for n ≥ 2. A default of zero makes a total function. -/
def gap (n : ℕ) := if h : (distances n).Nonempty then (distances n).min' h else 0

theorem mem_above {n d : ℕ} (hn : 0 < n) :
    d ∈ divisorsAboveOne n ↔ 1 < d ∧ d ∣ n := by
  rw [divisorsAboveOne, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨h,hd,_⟩
    have := Nat.pos_of_dvd_of_pos hd hn
    exact ⟨by omega, hd⟩
  · rintro ⟨h,hd⟩
    exact ⟨by omega, hd, hn.ne'⟩

private theorem distances_nonempty {n : ℕ} (hn : 2 ≤ n) : (distances n).Nonempty :=
  ⟨Nat.dist n (weight n), mem_image.mpr ⟨n, (mem_above (by omega)).2 ⟨hn,dvd_rfl⟩,rfl⟩⟩

theorem attained {n : ℕ} (hn : 2 ≤ n) :
    ∃ d, 1 < d ∧ d ∣ n ∧ gap n = Nat.dist n (weight d) := by
  have h := distances_nonempty hn
  obtain ⟨d,hd,he⟩ := mem_image.mp ((distances n).min'_mem h)
  have hh := (mem_above (by omega)).1 hd
  exact ⟨d, hh.1, hh.2, by rw [gap, dif_pos h, ← he]⟩

theorem gap_le {n d : ℕ} (hd : 1 < d) (hdiv : d ∣ n) (hn : 0 < n) :
    gap n ≤ Nat.dist n (weight d) := by
  have h : Nat.dist n (weight d) ∈ distances n :=
    mem_image.mpr ⟨d,(mem_above hn).2 ⟨hd,hdiv⟩,rfl⟩
  rw [gap, dif_pos ⟨_,h⟩]
  exact (distances n).min'_le _ h

theorem le_gap {n v : ℕ} (hn : 2 ≤ n)
    (h : ∀ d, 1 < d → d ∣ n → v ≤ Nat.dist n (weight d)) : v ≤ gap n := by
  obtain ⟨d,hd,hdiv,he⟩ := attained hn
  exact he ▸ h d hd hdiv

theorem divisor_dvd_distance {n d : ℕ} (hdiv : d ∣ n) : d ∣ Nat.dist n (weight d) := by
  obtain ⟨m,rfl⟩ := hdiv
  rw [weight, Nat.dist_mul_left]
  exact dvd_mul_right _ _

theorem split_divisor {p m d : ℕ} (hp : p.Prime) (h : d ∣ p*m) : p ∣ d ∨ d ∣ m := by
  by_cases hd : p ∣ d
  · exact Or.inl hd
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hd).symm).dvd_of_dvd_mul_left h)

theorem weight_mono_dvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : weight a ≤ weight b :=
  Nat.mul_le_mul (Nat.le_of_dvd hb hab)
    (Nat.le_of_dvd (Nat.totient_pos.mpr hb) (Nat.totient_dvd_of_dvd hab))

theorem weight_le_sq (d : ℕ) : weight d ≤ d^2 := by
  simpa [weight, sq] using Nat.mul_le_mul_left d (Nat.totient_le d)

theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = p*(p-1) := by
  rw [weight, Nat.totient_prime hp]

/-- The addition formulation retains the signed equality n − q(q−1) from the source. -/
def Band (q n : ℕ) : Prop := 2 ≤ n ∧ gap n + q*(q-1) = n

instance (q n : ℕ) : Decidable (Band q n) := inferInstanceAs (Decidable (_ ∧ _))

end TotientGap
