import CycleBounds
import CycleSpectralModel
import RealConjugates

namespace CycleExceptions

open Polynomial Matrix Module OMA.S_oeis_a401899

private noncomputable def inEnergy (p : ℤ[X]) : ℚ[X] :=
  (p.map (algebraMap ℤ ℚ)).comp (-(C 2)*X)

private theorem eval_inEnergy (p : ℤ[X]) (r : ℝ) :
    aeval r (inEnergy p) = aeval (-2*r) p := by
  rw [inEnergy, aeval_comp]
  simp only [map_mul, map_neg, aeval_X, map_ofNat]
  exact Polynomial.aeval_map_algebraMap ℚ _ _

theorem conjugate_loop {n : ℕ} {r y : ℝ} (hr : FibcycleSpectrum.raw n r = 1)
    (hy : aeval y (minpoly ℚ r) = 0) : FibcycleSpectrum.raw n y = 1 := by
  rw [raw_word, FibcycleRawBridge.realZeros] at hr ⊢
  have transport (p : ℤ[X]) (h : aeval (-2*r) p = 0) : aeval (-2*y) p = 0 := by
    rw [←eval_inEnergy] at h ⊢
    have d := minpoly.dvd ℚ r h
    have ed := Polynomial.aeval_dvd y d
    rw [hy] at ed
    exact zero_dvd_iff.mp ed
  exact ⟨transport _ hr.1, transport _ hr.2.1, transport _ hr.2.2.1, transport _ hr.2.2.2⟩

theorem rational_when_unique {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr : FibcycleSpectrum.raw n r = 1)
    (honly : ∀ y, FibcycleSpectrum.raw n y = 1 → y = r) : ∃ q : ℚ, (q:ℝ) = r := by
  let p := (lapInt n).charpoly.map (algebraMap ℤ ℚ)
  have eqp : p.map (algebraMap ℚ ℝ) = (lap n).charpoly := by
    rw [show p = (lapInt n).charpoly.map (algebraMap ℤ ℚ) by rfl, Polynomial.map_map,
      ←IsScalarTower.algebraMap_eq ℤ ℚ ℝ, char_integral]
  apply rational_of_unique_conjugate (p:=p) ((Matrix.charpoly_monic _).map _)
  · rw [eqp]; exact char_splits n
  · rw [←Polynomial.eval_map_algebraMap, eqp]
    exact loop_char_root hn hr
  · exact fun y hy => honly y (conjugate_loop hr hy)

theorem rational_repeats (n : ℕ) (hn : 3 ≤ n) (q : ℚ) :
    FibcycleSpectrum.raw n (q:ℝ) = 1 ↔
      (q = 1 ∧ n∈[20, 33, 53, 106]) ∨ (q = 2 ∧ n = 32) := by
  constructor
  · intro h
    have hi : IsIntegral ℤ q :=
      (loop_integral hn h).tower_bot (algebraMap ℚ ℝ).injective
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    change (z:ℚ) = q at hz
    subst q
    have key := (integer_loops n hn z).mp ((rational_loop n (z:ℚ)).mp h)
    rcases key with ⟨hz, h⟩ | ⟨hz, h⟩
    · exact Or.inl ⟨by exact_mod_cast hz, h⟩
    · exact Or.inr ⟨by exact_mod_cast hz, h⟩
  · rintro (⟨rfl, h⟩|⟨rfl, h⟩)
    · exact (rational_loop n 1).mpr (by simpa using (integer_loops n hn 1).mpr (Or.inl ⟨rfl, h⟩))
    · exact (rational_loop n 2).mpr (by simpa using (integer_loops n hn 2).mpr (Or.inr ⟨rfl, h⟩))

theorem rational_double (n : ℕ) (hn : 3 ≤ n) (q : ℚ) :
    finrank ℝ (Module.End.eigenspace (lap n).mulVecLin (q:ℝ)) = 2 ↔
      (q = 1 ∧ n∈[20, 33, 53, 106]) ∨ (q = 2 ∧ n = 32) := by
  cases n with
  | zero => omega
  | succ N => rw [FibcycleSpectrum.real_mult, FibcycleFixedRank.dim_two, one_smul, rational_repeats _ hn]

theorem deficit_one (n : ℕ) (hn : 3 ≤ n) : a n+1 = n ↔ n∈[33, 53, 106] := by
  have small (N d : ℕ) (hN : 3 ≤ N) (hN' : N ≤ 400) (hm : (N, d)∈exc) : a N+d = N :=
    (OMA.solution.1 N hN hN').1 (N, d) hm rfl
  constructor
  · intro hx
    have eqn := FibcycleSpectrum.periodic_count n hn
    have card : {r : ℝ | FibcycleSpectrum.raw n r = 1}.ncard = 1 := by omega
    obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp card
    have mem (y : ℝ) : FibcycleSpectrum.raw n y = 1 ↔ y = r := by
      change y∈{z : ℝ | FibcycleSpectrum.raw n z = 1} ↔ _
      rw [hr, Set.mem_singleton_iff]
    obtain ⟨q, rfl⟩ := rational_when_unique hn ((mem r).mpr rfl) (fun y => (mem y).mp)
    have key := (rational_repeats n hn q).mp ((mem _).mpr rfl)
    have h20 := small 20 5 (by decide) (by decide) (by decide)
    have h32 := small 32 8 (by decide) (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at key ⊢
    rcases key with ⟨_, h|h|h|h⟩|⟨_, h⟩ <;> first | tauto | (subst n; omega)
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl|rfl|rfl <;> exact small _ 1 (by decide) (by decide) (by decide)

end CycleExceptions
