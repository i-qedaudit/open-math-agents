import Bands
import PrimeFibers

open Finset

namespace TotientGap

/-- A direct comparison of the two prime divisors gives membership for every r > q. -/
theorem distinct_prime_partner {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    Band q (q*r) ↔ 2*(q*r) ≤ r*(r-1) + q*(q-1) := by
  have hq₂ := hq.two_le
  have hn : 2 ≤ q*r := by nlinarith
  have hqle : weight q ≤ q*r := by
    rw [weight_prime hq]
    exact Nat.mul_le_mul_left q (by omega)
  have hrge : q*r ≤ weight r := by
    rw [weight_prime hr, Nat.mul_comm q r]
    exact Nat.mul_le_mul_left r (by omega)
  constructor
  · intro hb
    have he := hb.2
    have hd := gap_le hr.one_lt (dvd_mul_left r q) (by omega)
    rw [Nat.dist_eq_sub_of_le hrge, weight_prime hr] at hd
    rw [weight_prime hr] at hrge
    omega
  · intro hi
    have hup := gap_le hq.one_lt (dvd_mul_right q r) (by omega)
    rw [Nat.dist_eq_sub_of_le_right hqle] at hup
    have hlo : q*r-weight q ≤ gap (q*r) := le_gap hn (by
      intro d hd hdiv
      rcases split_divisor hr (show d ∣ r*q by rwa [Nat.mul_comm]) with h | h
      · have hw := weight_mono_dvd h (by omega)
        rw [← weight_prime hr, ← weight_prime hq] at hi
        unfold Nat.dist
        omega
      · have he := ((Nat.dvd_prime hq).mp h).resolve_left (by omega)
        rw [he, Nat.dist_eq_sub_of_le_right hqle])
    rw [weight_prime hq] at hqle hup hlo
    exact ⟨hn,by omega⟩

theorem refined_exception {q n : ℕ} (hq : q.Prime) (he : n ∈ exceptions q) :
    ∃ m, n = q*m ∧ ¬m.Prime ∧ q-1 ≤ m ∧ (m ≤ q*(q-1) ∨ m = q^2) := by
  obtain ⟨m,hm⟩ := band_divisibility hq he.1
  subst n
  have hn := he.1.2
  have hcomp : ¬ m.Prime := fun h => he.2 ⟨m,h,rfl⟩
  have hlo : q*(q-1) ≤ q*m := by omega
  refine ⟨m,rfl,hcomp,(Nat.le_of_mul_le_mul_left hlo hq.pos),?_⟩
  rcases le_or_gt m (q*(q-1)) with h | h
  · exact Or.inl h
  · exact Or.inr (composite_partner hq h he.1 hcomp)

/-- Count the band above its last possible exception using an exact prime interval count. -/
theorem tail_count (q X : ℕ) (hq : q.Prime) :
    ((Ioc (q^3) X).filter (Band q)).card =
      ((Ioc (q^2) (X/q)).filter Nat.Prime).card := by
  apply card_bij' (fun n _ => n/q) (fun r _ => q*r)
  · intro n hn
    rcases mem_filter.mp hn with ⟨hin,hb⟩
    rcases mem_Ioc.mp hin with ⟨hlo,hhi⟩
    obtain ⟨r,hr,rfl⟩ := (beyond_cube hq hlo).mp hb
    rw [Nat.mul_div_cancel_left _ hq.pos]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩, hr⟩
    · exact Nat.lt_of_mul_lt_mul_left (by nlinarith : q*q^2 < q*r)
    · exact (Nat.le_div_iff_mul_le hq.pos).2 (by simpa only [mul_comm r q] using hhi)
  · intro r hr
    rcases mem_filter.mp hr with ⟨hin,hpr⟩
    rcases mem_Ioc.mp hin with ⟨hlo,hhi⟩
    have hlow : q^3 < q*r := by
      have h := (Nat.mul_lt_mul_left hq.pos).2 hlo
      nlinarith
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,?_⟩,(beyond_cube hq hlow).mpr ⟨r,hpr,rfl⟩⟩
    simpa only [mul_comm r q] using (Nat.le_div_iff_mul_le hq.pos).mp hhi
  · intro n hn
    exact Nat.mul_div_cancel' (band_divisibility hq (mem_filter.mp hn).2)
  · intro r _
    exact Nat.mul_div_cancel_left _ hq.pos

end TotientGap
