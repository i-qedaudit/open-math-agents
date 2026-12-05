import DyadicSource

namespace DiceValuation

open Polynomial FFL_A402341

/-- A product of two tails has one extra factor of two inside the target tail. -/
theorem tail_pair {D E : ℕ} {T U : ℤ[X]} (hT : T ∈ Tail D) (hU : U ∈ Tail E) :
    ∃ V ∈ Tail (D+E), T*U = C 2 * V := by
  let twice : ℤ[X] →ₗ[ℤ] ℤ[X] := (2 : ℤ) • LinearMap.id
  have inc : Tail D * Tail E ≤ (Tail (D+E)).map twice := by
    change Submodule.span ℤ _ * Submodule.span ℤ _ ≤ _
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, ⟨a, ha, ha', rfl⟩, q, ⟨b, hb, hb', rfl⟩, rfl⟩
    change gen D a * gen E b ∈ (Tail (D+E)).map twice
    rw [gen_mul D E a b ha' hb']
    have hs := s_add_le a b
    let e := s a+s b-s (a+b)
    refine ⟨(2 : ℤ)^e • gen (D+E) (a+b), Submodule.smul_mem _ _ (gen_mem (by omega) (by omega)), ?_⟩
    change (2 : ℤ) • ((2 : ℤ)^e • gen (D+E) (a+b)) = _
    rw [smul_smul, ←pow_succ']
    congr 2
    dsimp [e]
    omega
  obtain ⟨V,hV,hEq⟩ := inc (Submodule.mul_mem_mul hT hU)
  exact ⟨V,hV, by simpa [twice, smul_eq_C_mul] using hEq.symm⟩

/-- The integer k counts factors of two beyond those built into the generators of Tail. -/
def Raised (k D : ℕ) (P : ℤ[X]) : Prop :=
  ∃ T ∈ Tail D, P = (1+X)^(2*D) + C ((2 : ℤ)^k) * T

theorem square_raises {k D : ℕ} {P : ℤ[X]} (h : Raised k D P) :
    Raised (k+1) (2*D) (P^2) := by
  obtain ⟨T,hT,eqP⟩ := h
  obtain ⟨V,hV,hprod⟩ := tail_pair hT hT
  let A : ℤ[X] := (1+X)^(2*D)
  refine ⟨A*T + (2 : ℤ)^k • V, ?_, ?_⟩
  · rw [two_mul]
    exact add_mem (tail_shift D hT) (Submodule.smul_mem _ _ hV)
  · have hA : (1+X : ℤ[X])^(2*(2*D)) = A^2 := by
      rw [show 2*(2*D)=(2*D)*2 by omega, pow_mul]
    rw [hA, eqP, pow_succ (2:ℤ) k, map_mul, smul_eq_C_mul]
    simp only [map_ofNat] at hprod ⊢
    change (A+C ((2:ℤ)^k)*T)^2 = A^2+_*(A*T+_*V)
    linear_combination (C ((2 : ℤ)^k))^2 * hprod

theorem raised_iterate {D : ℕ} {P : ℤ[X]} (h : Good D P) (k : ℕ) :
    Raised k (2^k*D) (P^(2^k)) := by
  induction k with
  | zero =>
    obtain ⟨T,hT,hP⟩ := h
    simpa [Raised] using (show ∃ T ∈ Tail D, P = (1+X)^(2*D)+T from ⟨T,hT,hP⟩)
  | succ k ih =>
    have next := square_raises ih
    rw [←pow_mul] at next
    simpa only [pow_succ, show 2^k*2*D=2*(2^k*D) by ring] using next

theorem raised_coeff {k D : ℕ} {P : ℤ[X]} (h : Raised k D P) :
    (2:ℤ)^(s D+k+1) ∣ P.coeff D - ((2*D).choose D : ℤ) := by
  obtain ⟨T,hT,rfl⟩ := h
  rw [coeff_add, coeff_one_add_X_pow, coeff_C_mul, add_sub_cancel_left,
    show s D+k+1=k+(s D+1) by omega, pow_add]
  exact mul_dvd_mul_left _ (tail_coeff hT)

end DiceValuation
