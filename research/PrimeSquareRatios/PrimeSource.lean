import GapBounds
import OMAStatements.S_oeis_a263399

/-!
# Consequences for the registered prime sequence
-/

namespace PrimeRatios

open OMA.S_oeis_a263399

noncomputable def primeAt (i : ℕ) := Nat.nth Nat.Prime i

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime _
theorem primeAt_strictMono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem pr_at (n : ℕ) : pr n = (primeAt (n-1) : ℤ) := rfl
@[simp] theorem pr_succ (i : ℕ) : pr (i+1) = (primeAt i : ℤ) := by simp [pr_at]

theorem pr_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n) : pr m < pr n := by
  rw [pr_at, pr_at]
  exact_mod_cast primeAt_strictMono (show m-1 < n-1 by omega)

theorem pr_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : pr m ≤ pr n := by
  rcases hmn.eq_or_lt with rfl | h
  · rfl
  · exact (pr_lt hm h).le

theorem pr_two_le (n : ℕ) : 2 ≤ pr n := by
  rw [pr_at]
  exact_mod_cast (primeAt_prime (n-1)).two_le

/-- The hypotheses of Sun's conjecture, with its one-based indexing. -/
structure Hit (k : ℤ) (m n : ℕ) : Prop where
  first_pos : 0 < m
  ordered : m < n
  lower : -2*pr m < k
  upper : k ≤ 2*pr m
  eq_ratio :
    ((k+pr (m+1)^2 : ℤ) : ℚ) / ((k+pr m^2 : ℤ) : ℚ) =
    ((k+pr (n+1)^2 : ℤ) : ℚ) / ((k+pr n^2 : ℤ) : ℚ)

namespace Hit
variable {k : ℤ} {m n : ℕ} (e : Hit k m n)

noncomputable def collision : Collision where
  p := pr m
  h := pr (m+1)-pr m
  q := pr n
  H := pr (n+1)-pr n
  k := k
  hp := pr_two_le _
  hh := sub_pos.mpr (pr_lt e.first_pos (by omega))
  hq := by
    rw [add_sub_cancel]
    exact pr_mono (by omega) e.ordered
  hH := sub_pos.mpr (pr_lt (by have := e.ordered; omega) (by omega))
  lower := e.lower
  upper := e.upper
  cross := by
    have hp := pr_two_le m
    have hq := pr_lt e.first_pos e.ordered
    have hl := e.lower
    have hden : 0 < k+(pr m)^2 := by nlinarith [mul_nonneg (by omega : 0 ≤ pr m) (by omega : 0 ≤ pr m-2)]
    have hden' : 0 < k+(pr n)^2 := by nlinarith [mul_pos (sub_pos.mpr hq) (by omega : 0 < pr n+pr m)]
    have eqn := (div_eq_div_iff (by exact_mod_cast hden.ne') (by exact_mod_cast hden'.ne')).mp e.eq_ratio
    unfold Cross
    simp only [add_sub_cancel]
    exact_mod_cast eqn

theorem nonzero : e.collision.det ≠ 0 := by
  intro h
  change (pr (n+1)-pr n)*pr m - (pr (m+1)-pr m)*pr n = 0 at h
  have hprod : pr (m+1)*pr n = pr (n+1)*pr m := by linarith only [h]
  simp only [pr_at] at hprod
  have eqNat : primeAt ((m+1)-1)*primeAt (n-1) = primeAt ((n+1)-1)*primeAt (m-1) := by
    exact_mod_cast hprod
  have hd : primeAt (m-1) ∣ primeAt ((m+1)-1)*primeAt (n-1) := by
    rw [eqNat]; exact dvd_mul_left _ _
  have hp := primeAt_prime (m-1)
  rcases hp.dvd_mul.mp hd with hd | hd
  · have he := (Nat.prime_dvd_prime_iff_eq hp (primeAt_prime _)).mp hd
    exact (primeAt_strictMono (by have := e.first_pos; omega : m-1 < (m+1)-1)).ne he
  · have he := (Nat.prime_dvd_prime_iff_eq hp (primeAt_prime _)).mp hd
    exact (primeAt_strictMono (by have := e.first_pos; have := e.ordered; omega : m-1 < n-1)).ne he

private theorem pr_odd {j : ℕ} (h : 2 < pr j) : Odd (pr j) := by
  rw [pr_at] at h
  have hn : 2 < primeAt (j-1) := by exact_mod_cast h
  obtain ⟨a,ha⟩ := (primeAt_prime (j-1)).odd_of_ne_two (by omega)
  exact ⟨(a : ℤ), by rw [pr_at,ha]; push_cast; ring⟩

private theorem pr_mod {j : ℕ} (h : 2 < pr j) : pr j % 2 = 1 := by
  obtain ⟨a, ha⟩ := pr_odd h
  omega

theorem later_gap_two : 2 ≤ e.collision.H := by
  have hq := pr_lt e.first_pos e.ordered
  have h3 := pr_two_le m
  have h4 : pr n < pr (n+1) := pr_lt (by have := e.ordered; omega) (Nat.lt_succ_self n)
  obtain ⟨a,ha⟩ := pr_odd (show 2 < pr n by omega)
  obtain ⟨b,hb⟩ := pr_odd (show 2 < pr (n+1) by omega)
  change 2 ≤ pr (n+1)-pr n
  omega

noncomputable def halves (hp : 2 < pr m) : OddGaps e.collision := by
  let h := e.collision.h
  let H := e.collision.H
  have hP : pr m < pr (m+1) := pr_lt e.first_pos (Nat.lt_succ_self m)
  have hq := pr_lt e.first_pos e.ordered
  have hQ : pr n < pr (n+1) := pr_lt (by have := e.ordered; omega) (Nat.lt_succ_self n)
  have ha := pr_mod hp
  have hb := pr_mod (show 2 < pr (m+1) by omega)
  have hc := pr_mod (show 2 < pr n by omega)
  have hd := pr_mod (show 2 < pr (n+1) by omega)
  have he : h = pr (m+1)-pr m := rfl
  have hE : H = pr (n+1)-pr n := rfl
  exact ⟨1,h/2,H/2,by decide,by omega,by omega,by change h=2*1*(h/2); omega,
    by change H=2*1*(H/2); omega⟩

include e in
/-- All collisions beginning at an odd prime obey the sharper constant. -/
theorem odd_sixth_power (hp : 2 < pr m) : 64*pr n < (pr (n+1)-pr n)^6 :=
  (e.halves hp).sixth_power e.nonzero

include e in
/-- All larger primes in a collision are followed by an unusually large gap. -/
theorem sixth_power : pr n < (pr (n+1)-pr n)^6 := by
  by_cases hp : 2 < pr m
  · have := e.odd_sixth_power hp; have := pr_two_le n; omega
  · let z := e.collision
    have hP : z.p = 2 := by change pr m = 2; have := pr_two_le m; omega
    have hH : 2 ≤ z.H := e.later_gap_two
    have hqpos : 0 < z.q := by have := z.q_gt; omega
    have hh := z.hh
    have hb := (abs_lt.mp z.det_bound).1
    unfold Collision.det at hb
    rw [hP] at hb
    have hq : z.q < 4*z.H := by nlinarith [mul_nonneg (by omega : 0 ≤ z.h-1) hqpos.le]
    have h5 : (4 : ℤ) ≤ z.H^5 := by
      calc 4 ≤ (2 : ℤ)^5 := by decide
        _ ≤ z.H^5 := pow_le_pow_left₀ (by decide) hH _
    change z.q < z.H^6
    rw [pow_succ z.H 5]
    exact hq.trans_le (mul_le_mul_of_nonneg_right h5 (by omega))

include e in
theorem fixed_shift : pr n < (|k|+2)*(pr (n+1)-pr n)^2 := by
  let z := e.collision
  have h := z.fixed_shift e.nonzero
  have hh := z.hh; have hH := z.hH; have hq := z.q_gt; have hp := z.hp
  change z.q < (|z.k|+2)*z.H^2
  nlinarith [mul_nonneg (by omega : 0 ≤ z.h-1) (by omega : 0 ≤ z.q),
    mul_nonneg (by omega : 0 ≤ z.H-1) hH.le]

end Hit

theorem registered_iff : (type_of% @OMA.S_oeis_a263399.main) ↔
    ∀ k m n, Hit k m n → k = -9 ∧ m=5 ∧ n=11 := by
  constructor
  · intro h k m n e
    exact h _ _ _ e.first_pos e.ordered e.lower e.upper e.eq_ratio
  · intro h k m n hm hmn hlo hhi heq
    exact h k m n ⟨hm,hmn,hlo,hhi,heq⟩

end PrimeRatios
