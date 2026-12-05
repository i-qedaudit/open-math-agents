import DiceClassification
import DiceCentralSlice

namespace DiceValuation

open Polynomial FFL_A402341

private theorem residual_top (k : ℕ) (hk : 0 < k) :
    let m := 2^k
    let L := (m-1)+m
    let D := m*L
    ∃ T ∈ Tail L, castPoly ((geom (2*m))^2) = base L+T ∧
      (2:ℤ)^(s D+2) ∣ middle D L T - 4*((2*(D-m)).choose (D-m) : ℤ) := by
  let m := 2^k
  let a := m-1
  let L := a+m
  let D := m*L
  have hm : 0 < m := by dsimp [m]; positivity
  have ha : a < m := by dsimp [a]; omega
  have hL : 0 < L := by dsimp [L]; omega
  have hD : L ≤ D := Nat.le_mul_of_pos_left L hm
  have even : Even m := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact ⟨2^b,by dsimp [m]; rw [hb, pow_succ']; ring⟩
  obtain ⟨U,hU,eU⟩ := good_geom k
  obtain ⟨V,hV,eV⟩ := good_bit k
  change castPoly ((geom m)^2) = base a+U at eU
  change (1+X^m : ℤ[X])^2 = base m+V at eV
  change U ∈ Tail a at hU
  change V ∈ Tail m at hV
  have zero : (base m).eval (-1) = 0 := by
    have h : 2*m ≠ 0 := by omega
    simp [base,h]
  have four : V.eval (-1) = 4 := by
    have ee := congrArg (Polynomial.eval (-1)) eV
    simp only [eval_pow,eval_add,eval_one,eval_X,even.neg_one_pow,zero,zero_add] at ee
    norm_num at ee
    omega
  let T := base m*U + base a*V + U*V
  have hT : T ∈ Tail L := by
    apply add_mem _ (tail_mul hU hV)
    apply add_mem _ (tail_shift a hV)
    rw [Nat.add_comm a m]
    exact tail_shift m hU
  refine ⟨T,hT,?_,?_⟩
  · rw [geom_double m,mul_pow,castPoly_mul]
    have ep : castPoly ((1+X^m : ℕ[X])^2) = (1+X^m)^2 := by simp [castPoly]
    rw [ep,eU,eV,base_add]
    dsimp only [T]
    ring
  · have low := middle_low (k:=k) hL ha hU
    have top := middle_top (k:=k) hL even hV
    rw [four] at top
    have prod := middle_product hD hU hV
    have ex : middle D L (base m*U) = middle D a U := by
      change middle D (a+m) (base m*U) = _
      rw [Nat.add_comm a m]
      apply middle_shift
      simpa only [Nat.add_comm m a] using hD
    have ey : middle D L (base a*V) = middle D m V := middle_shift hD V
    change (2:ℤ)^(s D+2) ∣ middle D L T - 4*((2*(D-m)).choose (D-m) : ℤ)
    rw [show middle D L T = middle D a U + middle D m V + middle D L (U*V) by
          dsimp only [T]; rw [middle_add,middle_add,ex,ey]]
    have total : (2:ℤ)^(s D+2) ∣
        (middle D a U + (middle D m V - 4*((2*(D-m)).choose (D-m) : ℤ))) + middle D L (U*V) :=
      dvd_add (dvd_add low top) prod
    convert total using 1
    ring

private theorem fails_extra_bit {k D m : ℕ} {c : ℤ} (hdig : s D = s (D-m)+1)
    (h : ∃ z : ℤ, c = 2^k * (4*((2*(D-m)).choose (D-m) : ℤ) + 2^(s D+2)*z)) :
    ¬(2:ℤ)^(s D+k+2) ∣ c := by
  obtain ⟨z,rfl⟩ := h
  intro big
  rw [show s D+k+2=k+(s D+2) by omega,pow_add] at big
  have trim := (mul_dvd_mul_iff_left (show (2:ℤ)^k ≠ 0 by positivity)).mp big
  have core : (2:ℤ)^(s D+2) ∣ 4*((2*(D-m)).choose (D-m) : ℤ) :=
    (dvd_add_left (dvd_mul_right _ z)).mp trim
  rw [show s D+2=2+(s (D-m)+1) by omega, pow_add] at core
  have core' : (4:ℤ) * 2^(s (D-m)+1) ∣ 4*((2*(D-m)).choose (D-m) : ℤ) := by norm_num at core ⊢; exact core
  have nb := (mul_dvd_mul_iff_left (show (4:ℤ) ≠ 0 by decide)).mp core'
  have nat : 2^(s (D-m)+1) ∣ (2*(D-m)).choose (D-m) := by exact_mod_cast nb
  rw [←v_central] at nat
  exact pow_succ_padicValNat_not_dvd (Nat.choose_pos (by omega)).ne' nat

/-- At exponent 2^(k+1), a die with exactly that many faces attains the congruence bound. -/
theorem sharp_equal_faces (k : ℕ) (hk : 0 < k) :
    let b := 2^(k+1)
    let D := 2^k*(b-1)
    ¬(2:ℤ)^(s D+k+2) ∣ (((geom b)^b).coeff D : ℤ) - ((2*D).choose D : ℤ) := by
  let m := 2^k
  let L := (m-1)+m
  let D := m*L
  have hm : 0 < m := by dsimp [m]; positivity
  have hL : L = 2*m-1 := by dsimp [L]; omega
  have eL : L = 2*(m-1)+1 := by omega
  have b : 2^(k+1) = 2*m := pow_succ' _ _
  obtain ⟨T,hT,eT,far⟩ := residual_top k hk
  obtain ⟨u,eu⟩ := first_order_coeff hT k
  have hc : (((base L+T)^(2^k)).coeff D : ℤ) = (((geom (2*m))^(2*m)).coeff D : ℤ) := by
    change castPoly ((geom (2*m))^2) = base L+T at eT
    rw [←eT,←castPoly_pow,←pow_mul,castPoly_coeff]
  change ¬(2:ℤ)^(s (m*(2^(k+1)-1))+k+2) ∣
    (((geom (2^(k+1)))^(2^(k+1))).coeff (m*(2^(k+1)-1)) : ℤ) - _
  rw [b,←hL]
  apply fails_extra_bit (m:=m)
  · change s (2^k*L) = s (2^k*L-2^k)+1
    rw [eL]
    exact top_without_carry k (m-1)
  · change ∃ z : ℤ, (((geom (2*m))^(2*m)).coeff D : ℤ) - _ = _
    obtain ⟨v,ev⟩ := far
    change middle D L T - 4*((2*(D-m)).choose (D-m) : ℤ) = 2^(s D+2)*v at ev
    change ((base L+T)^(2^k)).coeff D - ((2*D).choose D : ℤ) =
      2^k*(middle D L T + 2^(s D+2)*u) at eu
    refine ⟨v+u,?_⟩
    rw [←hc,eu]
    linear_combination (2:ℤ)^k * ev

private def pairCount (b c n : ℕ) : ℕ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (if p.1 < b then 1 else 0) * (if p.2 < c then 1 else 0)

private theorem pair_coeff (b c n : ℕ) : (geom b * geom c).coeff n = pairCount b c n := by
  simp only [coeff_mul, geom_coeff, pairCount]

/-- A four-face and an eight-face die together attain the bound at the first even power. -/
theorem sharp_first_bit : ((geom 4 * geom 8)^2).coeff 10 = 108 ∧
    ¬(2:ℤ)^4 ∣ (((geom 4 * geom 8)^2).coeff 10 : ℤ) - ((20:ℕ).choose 10 : ℤ) := by
  have h : ((geom 4 * geom 8)^2).coeff 10 = 108 := by
    rw [pow_two, coeff_mul]
    simp only [pair_coeff]
    decide +kernel
  rw [h]
  decide +kernel

end DiceValuation
