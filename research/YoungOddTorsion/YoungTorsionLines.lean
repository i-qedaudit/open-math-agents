import Mathlib

/-! Relative degree bounds for a root of unity on an affine torsion line. -/

namespace YoungTorsionLines

open Polynomial
open scoped IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem adjoin_root_degree_le {z : L} (f : K[X]) (hf : f ≠ 0)
    (hz : aeval z f = 0) :
    Module.finrank K K⟮z⟯ ≤ f.natDegree := by
  have hi : IsIntegral K z := (isAlgebraic_iff_isIntegral).mp ⟨f, hf, hz⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact natDegree_le_of_dvd (minpoly.dvd K z hz) hf

theorem conductor_bound [NumberField K] [CharZero L]
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {a : K} (ha : IsPrimitiveRoot a d) {z : L} (hz : IsPrimitiveRoot z n)
    (f : K[X]) (hf : f ≠ 0) (hzero : aeval z f = 0) :
    (d.lcm n).totient ≤ Module.finrank ℚ K * f.natDegree := by
  let E := K⟮z⟯
  have hi : IsIntegral K z := (isAlgebraic_iff_isIntegral).mp ⟨f, hf, hzero⟩
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hi
  let : FiniteDimensional ℚ E := Module.Finite.trans K E
  let b : E := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hb : IsPrimitiveRoot b n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have hc := ha.map_of_injective (algebraMap K E).injective
  have hdim := hc.lcm_totient_le_finrank hb
    (K := ℚ) (cyclotomic.irreducible_rat (Nat.lcm_pos hd hn))
  rw [← Module.finrank_mul_finrank ℚ K E] at hdim
  exact hdim.trans (Nat.mul_le_mul_left _ (adjoin_root_degree_le f hf hzero))

theorem cyclotomic_line_bound [NumberField K] [CharZero L]
    {d n : ℕ} [NeZero d] (hn : 0 < n) [IsCyclotomicExtension {d} ℚ K]
    {z : L} (hz : IsPrimitiveRoot z n)
    (f : K[X]) (hf : f ≠ 0) (hzero : aeval z f = 0) :
    (d.lcm n).totient ≤ d.totient * f.natDegree := by
  have h := conductor_bound (NeZero.pos d) hn
    (IsCyclotomicExtension.zeta_spec d ℚ K) hz f hf hzero
  simpa only [IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos d))] using h

end YoungTorsionLines
