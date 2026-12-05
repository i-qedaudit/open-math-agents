import PrimeSource

namespace PrimeRatios.Hit

open OMA.S_oeis_a263399

variable {k : ℤ} {m n : ℕ} (e : Hit k m n)

include e in
theorem first_two_bound (hp : pr m = 2) : pr n < 4*(pr (n+1)-pr n) := by
  let z := e.collision
  have hP : z.p = 2 := hp
  have hqpos : 0 < z.q := by have := z.q_gt; have := z.hp; omega
  have hh := z.hh
  have hb := (abs_lt.mp z.det_bound).1
  unfold Collision.det at hb
  rw [hP] at hb
  change z.q < 4*z.H
  nlinarith [mul_nonneg (by omega : 0 ≤ z.h-1) hqpos.le]

include e in
/-- These are the three record bounds supplied by Table 8 of Oliveira e Silva,
Herzog and Pardi for a starting prime at most four quintillion. -/
theorem record_reduction
    (first : pr n < 80873624627234849 → pr (n+1)-pr n ≤ 1198)
    (middle : pr n < 352521223451364323 → pr (n+1)-pr n ≤ 1272)
    (last : pr (n+1)-pr n ≤ 1476) : pr (n+1)-pr n ≤ 1198 := by
  by_cases hlow : pr n < 80873624627234849
  · exact first hlow
  by_cases hp : 2 < pr m
  · have h := e.odd_sixth_power hp
    have hpos : 0 ≤ pr (n+1)-pr n := by
      have hn := e.first_pos; have hmn := e.ordered
      exact sub_nonneg.mpr (pr_mono (by omega) (by omega))
    by_cases hm : pr n < 352521223451364323
    · have hb := pow_le_pow_left₀ hpos (middle hm) 6
      change (pr (n+1)-pr n)^6 ≤ 4235675372890619904 at hb
      omega
    · have hb := pow_le_pow_left₀ hpos last 6
      change (pr (n+1)-pr n)^6 ≤ 10339943005967486976 at hb
      omega
  · have h := e.first_two_bound (by have := pr_two_le m; omega)
    omega

include e in
/-- A relative upper bound for the later gap forces the earlier prime to be large. -/
theorem relative_bound (M : ℤ) (shortGap : M*(pr (n+1)-pr n) ≤ pr n) :
    M*(pr (m+1)-pr m) < pr m+2 := by
  let z := e.collision
  have hraw := (abs_lt.mp z.det_bound).1
  change -(2*z.H) < z.H*z.p-z.h*z.q at hraw
  change M*z.H ≤ z.q at shortGap
  have h := mul_le_mul_of_nonneg_left shortGap z.hh.le
  have hmul : (M*z.h)*z.H < (z.p+2)*z.H := by nlinarith only [hraw,h]
  exact lt_of_mul_lt_mul_right hmul z.hH.le

include e in
/-- The corrected Cully-Hugill--Lee interval bound supplies this premise above
four quintillion. It applies uniformly to every later prime. -/
theorem early_prime_exclusion (shortGap : 38999999*(pr (n+1)-pr n) ≤ pr n) :
    77999996 < pr m := by
  have h := e.relative_bound 38999999 shortGap
  by_cases hp : 2 < pr m
  · let f := e.halves hp
    have he : pr (m+1)-pr m = 2*1*f.u := f.first
    have hu := f.hu
    omega
  · have hh : 0 < pr (m+1)-pr m := e.collision.hh
    omega

end PrimeRatios.Hit
