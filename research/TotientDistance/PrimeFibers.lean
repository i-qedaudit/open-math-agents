import GapFibers

open Finset

namespace TotientGap

private theorem upper_center {p : ℕ} (hp : p.Prime) : weight p + p = p^2 := by
  calc
    _ = p*((p-1)+1) := by rw [weight_prime hp]; ring
    _ = _ := by rw [Nat.sub_add_cancel hp.one_le]; ring

private theorem lower_center {p : ℕ} (hp : p.Prime) : p*(p-2) + p = weight p := by
  calc
    _ = p*((p-2)+1) := by ring
    _ = _ := by rw [weight_prime hp, show p-2+1 = p-1 by have := hp.two_le; omega]

/-- The prime-square identity in the OEIS entry. -/
theorem prime_square {p : ℕ} (hp : p.Prime) : gap (p^2) = p := by
  have hp₂ := hp.two_le
  have hcenter := upper_center hp
  have hn : 2 ≤ p^2 := by nlinarith
  have hdist : Nat.dist (p^2) (weight p) = p := by unfold Nat.dist; omega
  apply Nat.le_antisymm
  · exact (gap_le hp.one_lt (dvd_pow_self p (by decide : 2 ≠ 0)) (by omega)).trans_eq hdist
  · apply le_gap hn
    intro d hd hdiv
    have hdmem := Nat.mem_divisors.mpr ⟨hdiv, show p^2 ≠ 0 by omega⟩
    obtain ⟨j,hj,rfl⟩ := (Nat.mem_divisors_prime_pow hp 2).mp hdmem
    interval_cases j
    · simp at hd
    · simp [hdist]
    · have hphi : 2 ≤ (p^2).totient := by
        rw [Nat.totient_prime_pow hp (by decide)]
        norm_num
        have h := Nat.mul_le_mul_left p (by omega : 1 ≤ p-1)
        omega
      have h := Nat.mul_le_mul_left (p^2) hphi
      have hh : p^2 + p ≤ p^2 * (p^2).totient := by nlinarith
      unfold Nat.dist weight
      omega

theorem prime_lower_index {p : ℕ} (hp : p.Prime) (ho : 3 ≤ p) : gap (p*(p-2)) = p := by
  have hcenter := lower_center hp
  have hn : 2 ≤ p*(p-2) := by nlinarith [Nat.mul_le_mul_left p (by omega : 1 ≤ p-2)]
  have hdist : Nat.dist (p*(p-2)) (weight p) = p := by unfold Nat.dist; omega
  apply Nat.le_antisymm
  · exact (gap_le hp.one_lt (dvd_mul_right ..) (by omega)).trans_eq hdist
  · apply le_gap hn
    intro d hd hdiv
    rcases split_divisor hp hdiv with h | h
    · have hh := weight_mono_dvd h (by omega)
      unfold Nat.dist
      omega
    · have hdle := Nat.le_of_dvd (by omega : 0 < p-2) h
      have hφ := Nat.totient_lt d hd
      have hw : weight d ≤ (p-2)*(p-3) :=
        Nat.mul_le_mul hdle (by omega)
      have he : p*(p-2) = (p-2)*(p-3) + 3*(p-2) := by
        have h' := Nat.sub_add_cancel ho
        nlinarith [congrArg (fun z => (p-2)*z) h']
      unfold Nat.dist
      omega

/-- All indices yielding an odd prime value. -/
theorem odd_prime_fiber {p : ℕ} (hp : p.Prime) (ho : 3 ≤ p) :
    fiber p = {p^2, p*(p-2)} := by
  ext n
  rw [mem_fiber hp.pos, mem_insert, mem_singleton]
  have hu := upper_center hp
  have hl := lower_center hp
  constructor
  · rintro ⟨hn,he⟩
    obtain ⟨d,hd,hdiv,hgap⟩ := attained hn
    have hdv := divisor_dvd_distance hdiv
    rw [← hgap, he] at hdv
    obtain rfl : d = p := ((Nat.dvd_prime hp).mp hdv).resolve_left (by omega)
    unfold Nat.dist at hgap
    omega
  · rintro (rfl | rfl)
    · exact ⟨by nlinarith,prime_square hp⟩
    · exact ⟨by nlinarith [Nat.mul_le_mul_left p (by omega : 1 ≤ p-2)], prime_lower_index hp ho⟩

theorem fiber_one : fiber 1 = ∅ := by decide

theorem fiber_two : fiber 2 = {4} := by decide

theorem odd_prime_equality {p : ℕ} (hp : p.Prime) (ho : 3 ≤ p) :
    (fiber p).card = 2*(p.divisors.card - 1) := by
  have hu := upper_center hp
  have hl := lower_center hp
  rw [odd_prime_fiber hp ho, hp.divisors]
  simp [show p^2 ≠ p*(p-2) by omega, show 1 ≠ p by omega]

/-- Colmant's Conjecture 1.25 on the nondegenerate domain v ≥ 2. -/
theorem equality_iff {v : ℕ} (hv : 2 ≤ v) :
    (fiber v).card = 2*(v.divisors.card-1) ↔ v.Prime ∧ Odd v := by
  by_cases h : v = 2
  · subst v
    decide
  by_cases hp : v.Prime
  · exact ⟨fun _ => ⟨hp,hp.odd_of_ne_two h⟩, fun _ => odd_prime_equality hp (by omega)⟩
  · exact ⟨fun he => False.elim ((composite_strict hv hp).ne he), fun he => (hp he.1).elim⟩

/-- On the entire positive domain of Proposition 1.23 the empty fiber at one also attains equality. -/
theorem positive_equality_iff {v : ℕ} (hv : 0 < v) :
    (fiber v).card = 2*(v.divisors.card-1) ↔ v=1 ∨ (v.Prime ∧ Odd v) := by
  by_cases h : v=1
  · subst v
    decide
  · simpa [h] using equality_iff (by omega : 2 ≤ v)

end TotientGap
