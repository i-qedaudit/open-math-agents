import DiceDigits
import DiceLifting

namespace DiceValuation

open Polynomial FFL_A402341

noncomputable def base (D : ℕ) : ℤ[X] := (1+X)^(2*D)

theorem base_add (D E : ℕ) : base (D+E) = base D * base E := by
  simp only [base,Nat.mul_add,pow_add]

theorem base_shift {D E : ℕ} (h : D ≤ E) {T : ℤ[X]} (ht : T ∈ Tail D) :
    base (E-D)*T ∈ Tail E := by
  have hw := tail_shift (E-D) ht
  rwa [Nat.sub_add_cancel h] at hw

/-- Squaring one tail gains two additional factors of two. -/
theorem square_four {D : ℕ} {T : ℤ[X]} (ht : T ∈ Tail D) :
    ∃ V ∈ Tail (D+D), T^2 = C 4 * V := by
  induction ht using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,hj,hD,rfl⟩ := hp
    have pos : 0 < s j := by
      by_contra! hz
      have := (digit_zero j).mp (by omega)
      omega
    have eqs : s (j+j) = s j := by simpa only [two_mul] using s_two_mul j
    let W := gen (D+D) (j+j)
    have hW : W ∈ Tail (D+D) := gen_mem (by omega) (by omega)
    refine ⟨(2:ℤ)^(s j-1) • W, Submodule.smul_mem _ _ hW, ?_⟩
    rw [pow_two, gen_mul D D j j hD hD, eqs,
      show s j+s j+1-s j = (s j-1)+2 by omega, pow_add, smul_eq_C_mul, smul_eq_C_mul, map_mul]
    change _ * W = _ * (_ * W)
    rw [show (2:ℤ)^2 = 4 by decide]
    ring
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨V,hV,ev⟩ := ihx
    obtain ⟨W,hW,ew⟩ := ihy
    obtain ⟨Q,hQ,eqQ⟩ := tail_pair hx hy
    refine ⟨V+W+Q, add_mem (add_mem hV hW) hQ, ?_⟩
    simp only [map_ofNat] at ev ew eqQ ⊢
    linear_combination ev+ew+2*eqQ
  | smul c p _ ih =>
    obtain ⟨V,hV,ev⟩ := ih
    refine ⟨c^2 • V, Submodule.smul_mem _ _ hV, ?_⟩
    simp only [smul_eq_C_mul, map_pow, mul_pow, ev]
    ring

/-- The first correction at every doubled exponent is the transported correction from the square. -/
theorem first_order {L : ℕ} {T : ℤ[X]} (ht : T ∈ Tail L) (k : ℕ) :
    let D := 2^k*L
    ∃ U ∈ Tail D, (base L+T)^(2^k) = base D +
      C ((2:ℤ)^k) * (base (D-L)*T + C 2*U) := by
  induction k with
  | zero =>
    dsimp only
    simp [base]
  | succ k ih =>
    let D := 2^k*L
    change ∃ U ∈ Tail D, _ = base D + C ((2:ℤ)^k) * (base (D-L)*T + C 2*U) at ih
    obtain ⟨U,hU,eqU⟩ := ih
    have leD : L ≤ D := by
      dsimp [D]
      exact Nat.le_mul_of_pos_left L (by positivity)
    let H := base (D-L)*T + C 2*U
    have hH : H ∈ Tail D := by
      apply add_mem (base_shift leD ht)
      simpa only [smul_eq_C_mul] using (Submodule.smul_mem (Tail D) (2:ℤ) hU)
    obtain ⟨V,hV,ev⟩ := square_four hH
    have step : 2^(k+1)*L = D+D := by dsimp [D]; rw [pow_succ]; ring
    dsimp only
    rw [step]
    refine ⟨base D*U + (2:ℤ)^k • V, add_mem (tail_shift D hU) (Submodule.smul_mem _ _ hV), ?_⟩
    rw [base_add D D, show D+D-L=D+(D-L) by omega, base_add D (D-L),
      pow_succ (2:ℕ) k, pow_mul, eqU, pow_succ (2:ℤ) k, map_mul, smul_eq_C_mul]
    dsimp [H] at ev
    simp only [map_ofNat] at ev ⊢
    linear_combination (C ((2:ℤ)^k))^2 * ev

theorem first_order_coeff {L : ℕ} {T : ℤ[X]} (ht : T ∈ Tail L) (k : ℕ) :
    let D := 2^k*L
    ∃ u : ℤ, ((base L+T)^(2^k)).coeff D - ((2*D).choose D : ℤ) =
      2^k * ((base (D-L)*T).coeff D + 2^(s D+2)*u) := by
  let D := 2^k*L
  obtain ⟨U,hU,eqU⟩ := first_order ht k
  obtain ⟨u,eu⟩ := tail_coeff hU
  refine ⟨u, ?_⟩
  rw [eqU,coeff_add,coeff_C_mul,coeff_add,coeff_C_mul,eu]
  change (base D).coeff D + _ - _ = _
  rw [base,coeff_one_add_X_pow]
  change _ = 2^k * (_ + 2^(s D+2)*u)
  rw [show s D+2=(s D+1)+1 by omega, pow_succ]
  ring

end DiceValuation
