import IntervalPolynomials
import Survivors

/-! The integer Vandermonde coefficient is one in characteristic p at every prime-power order. -/

namespace Wronskian
open Finset MvPolynomial

theorem field_coefficient (K : Type*) [Field K] [Fintype K] :
    (integerCoefficient (Fintype.card K) : K) = 1 := by
  classical
  let q := Fintype.card K
  let m := 2*q-1
  have hq : 0 < q := Fintype.card_pos
  have hg := grid_coefficient (reducedPolynomial K m)
    (by simpa [m] using interval_degree_bound (R := K) q hq)
  have hs : (∑ t : Fin m → K, eval t (reducedPolynomial K m)) = -1 := by
    simp_rw [eval_reduced]
    exact (sum_visits m 0 (fun w => far (0::w))).trans (sum_far_grid (0 : K))
  have hm : Odd m := ⟨q-1, by dsimp [m]; omega⟩
  rw [Fintype.card_fin, hm.neg_one_pow, neg_one_mul] at hg
  rw [cast_integerCoefficient, diagonal_shift _ hq]
  exact neg_injective (hg.symm.trans hs)

theorem coefficient_prime_power (p a : ℕ) [Fact p.Prime] (ha : a ≠ 0) :
    integerCoefficient (p^a) ≡ 1 [ZMOD p] := by
  let K := GaloisField p a
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha
  apply (CharP.intCast_eq_intCast K p).mp
  simp only [Int.cast_one]
  simpa [hc] using field_coefficient K

theorem coefficient_prime (p : ℕ) [Fact p.Prime] : integerCoefficient p ≡ 1 [ZMOD p] := by
  simpa using coefficient_prime_power p 1 one_ne_zero

theorem coefficient_unit (p a : ℕ) [hp : Fact p.Prime] (ha : a ≠ 0) :
    ¬ (p : ℤ) ∣ integerCoefficient (p^a) := by
  have hm := coefficient_prime_power p a ha
  intro hd
  have h := Int.dvd_sub (Int.modEq_iff_dvd.mp hm) (dvd_neg.mpr hd)
  have : (p : ℤ) ∣ 1 := by convert h using 1; ring
  exact hp.out.not_dvd_one (by exact_mod_cast this)

end Wronskian
