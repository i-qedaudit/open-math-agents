import GapAlgebra

namespace PrimeRatios

theorem Collision.fixed_shift (z : Collision) (hn : z.det ≠ 0) :
    z.h*z.q < |z.k| * z.H^2+2*z.H := by
  have hd := abs_pos.mpr hn
  have hk : z.k ≠ 0 := by
    intro h
    have he := z.cross_det
    rw [h, zero_mul] at he
    rcases mul_eq_zero.mp he.symm with ha | ha
    · exact hn (neg_eq_zero.mp ha)
    · exact z.total_pos.ne' ha
  have hdt := z.det_shift_bound hk
  have hp := z.hp; have hH := z.hH
  have hpp : z.p < |z.k| * z.H := by
    nlinarith only [hdt, mul_nonneg (by omega : 0 ≤ |z.det|-1) (by omega : 0 ≤ z.p)]
  have ht := (abs_lt.mp z.det_bound).1
  unfold Collision.det at ht
  nlinarith only [ht, mul_lt_mul_of_pos_right hpp hH]

namespace OddGaps

variable {z : Collision} (f : OddGaps z)

/-- The size bound retains the determinant and the two normalized gaps. -/
theorem detailed_bound (hn : z.det ≠ 0) : z.q < f.g^2*f.u*f.v^2*|f.d| * f.C := by
  have hu := f.hu; have hv := f.hv; have hg := f.hg
  have hc := f.C_pos; have hs := f.s_pos
  have hd := abs_pos.mpr (f.d_ne hn)
  have hdg := f.strict_d
  have hsq : 0 < f.g^2*f.C^2-f.d^2 := by
    rw [← sq_abs f.d]
    nlinarith only [mul_pos (sub_pos.mpr hdg) (add_pos (mul_pos hg hc) hd)]
  have hpos : 0 < f.u*f.v*|f.d| * (f.g^2*f.C^2-f.d^2) := by positivity
  have hdiv : f.s ∣ f.u*f.v*|f.d| * (f.g^2*f.C^2-f.d^2) := by
    rcases le_or_gt 0 f.d with hd0 | hd0
    · rw [abs_of_nonneg hd0]; exact f.divides
    · rw [abs_of_neg hd0]
      convert! dvd_neg.mpr f.divides using 1
      ring
  have hsu := Int.le_of_dvd hpos hdiv
  have hs' : f.s ≤ f.u*f.v*|f.d| * (f.g^2*f.C^2) :=
    hsu.trans (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg f.d]) (by positivity))
  have hshift : f.u*f.d < (f.g*f.v)*f.C := by
    calc f.u*f.d ≤ f.u*|f.d| := mul_le_mul_of_nonneg_left (le_abs_self _) hu.le
      _ < f.u*(f.g*f.C) := mul_lt_mul_of_pos_left hdg hu
      _ ≤ f.v*(f.g*f.C) := mul_le_mul_of_nonneg_right f.order.le (by positivity)
      _ = _ := by ring
  have hlin := f.linear_b
  unfold b at hlin
  have hq : f.C*z.q < f.v*f.s := by nlinarith only [hlin,hshift]
  have hcr : f.C*z.q < f.C*(f.g^2*f.u*f.v^2*|f.d| * f.C) := by
    calc f.C*z.q < f.v*f.s := hq
      _ ≤ f.v*(f.u*f.v*|f.d| * (f.g^2*f.C^2)) := mul_le_mul_of_nonneg_left hs' hv.le
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left hcr hc.le

/-- A uniform bound on the later prime in terms of the normalized gaps. -/
theorem later_bound (hn : z.det ≠ 0) : z.q < f.g^2*f.v^6 := by
  have hu := f.hu; have hv := f.hv; have hc := f.C_pos; have huv := f.order
  have ham : 4*f.u*(f.v-f.u) ≤ f.v^2 := by nlinarith only [sq_nonneg (f.v-2*f.u)]
  have hprod := mul_le_mul ham (show f.v+f.u ≤ 2*f.v by omega)
    (show 0 ≤ f.v+f.u by omega) (sq_nonneg _)
  have huc : 2*f.u*f.C ≤ f.v^3 := by unfold C; nlinarith only [hprod]
  calc z.q < f.g^2*f.u*f.v^2*|f.d| * f.C := f.detailed_bound hn
    _ ≤ f.g^2*f.u*f.v^2*(2*f.v)*f.C := by gcongr; exact f.d_bound.le
    _ = (f.g^2*f.v^3)*(2*f.u*f.C) := by ring
    _ ≤ (f.g^2*f.v^3)*f.v^3 := mul_le_mul_of_nonneg_left huc (by positivity)
    _ = _ := by ring

include f in
theorem sixth_power (hn : z.det ≠ 0) : 64*z.q < z.H^6 := by
  have h := f.later_bound hn
  have hg : 1 ≤ f.g := f.hg
  have hv := f.hv
  have hg' : f.g^2 ≤ f.g^6 := pow_le_pow_right₀ hg (by decide)
  rw [f.second]
  calc 64*z.q < 64*(f.g^2*f.v^6) := by omega
    _ ≤ 64*(f.g^6*f.v^6) := by gcongr
    _ = _ := by ring

end OddGaps
end PrimeRatios
