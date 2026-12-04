import Mathlib

/-!
# Prime counts between consecutive prime squares

The zero-based sequence of primes is denoted by `nthPrime`. The function
`intervalPrimeCount` counts primes strictly between the squares of successive
terms of this sequence, as in the formal statement of Brocard's conjecture.

The proof uses Chebyshev's upper and lower bounds and Bertrand's postulate.
For each real c below 1/4, infinitely many intervals (p², q²) contain at
least c p primes. For every sufficiently large integer x, there is such an
interval with x < p < 64x and at least p/8 primes. These frequency estimates
leave the eventual uniform bound open.

Author: @i-qedaudit. The current classification of the uniform conjecture is at
https://github.com/google-deepmind/formal-conjectures/pull/9002 .
-/

namespace BrocardPrimeSquares
open Finset Filter
open scoped BigOperators

noncomputable abbrev nthPrime (n : ℕ) := Nat.nth Nat.Prime n
noncomputable def intervalPrimeCount (n : ℕ) := ((Ioo ((nthPrime n)^2) ((nthPrime (n+1))^2)).filter Nat.Prime).card

lemma p_mono : Monotone nthPrime := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone

lemma pi_at_p (n : ℕ) : (nthPrime n).primeCounting = n+1 := by
  change Nat.count Nat.Prime (nthPrime n+1) = n+1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime n)]
  change (nthPrime n).primeCounting' + 1 = n+1
  rw [Nat.primeCounting'_nth_eq]

lemma telescope (n : ℕ) : intervalPrimeCount n + ((nthPrime n)^2).primeCounting = ((nthPrime (n+1))^2).primeCounting := by
  have hle : (nthPrime n)^2 ≤ (nthPrime (n+1))^2 := Nat.pow_le_pow_left (p_mono (Nat.le_succ n)) _
  have hs : Nat.primesLE ((nthPrime n)^2) ⊆ Nat.primesLE ((nthPrime (n+1))^2) := fun r hr =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hr).trans hle, Nat.prime_of_mem_primesLE hr⟩
  have he : (Ioo ((nthPrime n)^2) ((nthPrime (n+1))^2)).filter Nat.Prime =
      Nat.primesLE ((nthPrime (n+1))^2) \ Nat.primesLE ((nthPrime n)^2) := by
    apply Finset.ext
    intro r
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioo, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hl,hu⟩, hr⟩
      exact ⟨⟨hu.le,hr⟩, fun h => (not_le_of_gt hl) h.1⟩
    · rintro ⟨⟨hu,hr⟩,hl⟩
      have hne : r ≠ (nthPrime (n+1))^2 := fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (h ▸ hr)
      exact ⟨⟨lt_of_not_ge (fun h => hl ⟨h,hr⟩), lt_of_le_of_ne hu hne⟩,hr⟩
  unfold intervalPrimeCount
  rw [he, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, Finset.card_sdiff_add_card_eq_card hs]

lemma bounded_sum {c : ℝ} (hc : 0 ≤ c) (N J : ℕ)
    (h : ∀ n ≥ N, n < J → (intervalPrimeCount n : ℝ) ≤ c * (nthPrime n : ℝ)) :
    ∀ n ≥ N, n ≤ J → (((nthPrime n)^2).primeCounting : ℝ) ≤
      (((nthPrime N)^2).primeCounting : ℝ) + c * (nthPrime n : ℝ) * ((nthPrime n).primeCounting : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    have hnon : 0 ≤ c * (nthPrime N : ℝ) * ((nthPrime N).primeCounting : ℝ) := by positivity
    linarith
  | succ k hk ih =>
    intro hkJ
    specialize ih (by omega)
    have htel := telescope k
    have he : (((nthPrime (k+1))^2).primeCounting : ℝ) = (intervalPrimeCount k : ℝ) + (((nthPrime k)^2).primeCounting : ℝ) := by
      exact_mod_cast htel.symm
    have hm : (nthPrime k : ℝ) ≤ (nthPrime (k+1) : ℝ) := by exact_mod_cast p_mono (Nat.le_succ k)
    rw [pi_at_p k] at ih
    rw [pi_at_p (k+1), he]
    push_cast at ih ⊢
    calc
      _ ≤ c*(nthPrime k : ℝ) + ((((nthPrime N)^2).primeCounting : ℝ) + c*(nthPrime k : ℝ)*((k:ℝ)+1)) :=
        add_le_add (h k hk (by omega)) ih
      _ = (((nthPrime N)^2).primeCounting : ℝ) + c*(nthPrime k : ℝ)*((k:ℝ)+1+1) := by ring
      _ ≤ _ := by gcongr

lemma accumulated_bound {c : ℝ} (hc : 0 ≤ c) (N : ℕ)
    (h : ∀ n ≥ N, (intervalPrimeCount n : ℝ) ≤ c * (nthPrime n : ℝ)) :
    ∀ n ≥ N, (((nthPrime n)^2).primeCounting : ℝ) ≤
      (((nthPrime N)^2).primeCounting : ℝ) + c * (nthPrime n : ℝ) * ((nthPrime n).primeCounting : ℝ) :=
  fun n hn => bounded_sum hc N n (fun i hi _ => h i hi) n hn le_rfl

/-- Chebyshev's estimates imply the square-range prime count eventually exceeds
any constant plus c times the endpoint times its prime count, for c < 1/4. -/
lemma square_surplus {c : ℝ} (hc : 0 ≤ c) (hquarter : c < 1/4) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C + c * (m:ℝ) * (m.primeCounting : ℝ) < ((m^2).primeCounting : ℝ) := by
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hfour : Real.log 4 = 2*l := by
    have h := Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  let eps := (1-4*c)*l
  let u := Real.log 4 + eps
  let d := l-2*c*u
  have he : 0 < eps := mul_pos (by linarith) hl
  have hd : 0 < d := by
    have h₁ : 0 < 1-2*c := by linarith
    have h₂ : 0 < 1-4*c := by linarith
    have h := mul_pos (mul_pos h₁ h₂) hl
    dsimp [d,u,eps]
    rw [hfour]
    nlinarith only [h]
  have hup : ∀ᶠ m : ℕ in atTop, (m.primeCounting : ℝ) ≤ u * m / Real.log m := by
    simpa [u] using (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le he)
  have hsize : ∀ᶠ m : ℕ in atTop, (2*|C|+2)/d < (m:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop _
  filter_upwards [hup,hsize,eventually_ge_atTop (2:ℕ)] with m hu hbig hm
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hlog_le : Real.log (m:ℝ) ≤ (m:ℝ) := by linarith [Real.log_le_sub_one_of_pos hmpos]
  have hplus : Real.log ((m:ℝ)^2+1) ≤ 2*(m:ℝ) := calc
    _ ≤ Real.log (((m:ℝ)+1)^2) := Real.log_le_log (by positivity) (by nlinarith only [hmpos])
    _ = 2 * Real.log ((m:ℝ)+1) := by rw [Real.log_pow]; norm_num
    _ ≤ 2*(m:ℝ) := by linarith [Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)+1 by positivity)]
  have hupper := (le_div_iff₀ hlog).mp hu
  have hmain : 2*c*(m:ℝ)*((m.primeCounting:ℝ)*Real.log m) ≤ 2*c*u*(m:ℝ)^2 := by
    calc
      _ ≤ 2*c*(m:ℝ)*(u*(m:ℝ)) := mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = _ := by ring
  have hC : C * Real.log (m:ℝ) ≤ |C| * (m:ℝ) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hlog.le).trans
      (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg C))
  have hslack := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hbig) hmpos
  have hlower := Chebyshev.pi_ge (m^2)
  push_cast at hlower
  rw [Real.log_pow] at hlower
  norm_num only [Nat.cast_ofNat] at hlower
  apply lt_of_lt_of_le _ hlower
  apply (lt_div_iff₀ (by positivity : 0 < (2:ℝ)*Real.log m)).mpr
  dsimp [d] at hslack
  nlinarith only [hmain,hC,hslack,hplus]

lemma p_atTop : Tendsto nthPrime atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  have h := Nat.add_two_le_nth_prime n
  exact hn.trans (by change n ≤ Nat.nth Nat.Prime n; omega)

theorem frequently_linear {c : ℝ} (hc : c < 1/4) :
    ∃ᶠ n : ℕ in atTop, c*(nthPrime n : ℝ) ≤ (intervalPrimeCount n : ℝ) := by
  by_cases h0 : 0 ≤ c
  · by_contra hbad
    have hh : ∀ᶠ n : ℕ in atTop, (intervalPrimeCount n : ℝ) ≤ c * (nthPrime n : ℝ) :=
      (not_frequently.mp hbad).mono fun _ h => (lt_of_not_ge h).le
    obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    have hx := p_atTop.eventually (square_surplus h0 hc (((nthPrime N)^2).primeCounting : ℝ))
    obtain ⟨n,hn,hex⟩ := ((eventually_ge_atTop N).and hx).exists
    exact (not_le_of_gt hex) (accumulated_bound h0 N hN n hn)
  · apply Eventually.frequently
    exact Eventually.of_forall (fun n => (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0)
      (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _))

theorem arbitrarily_many (K N : ℕ) :
    ∃ n ≥ N, K ≤ intervalPrimeCount n := by
  have h := frequently_linear (c:=(1/8:ℝ)) (by norm_num)
  obtain ⟨n,hn,hK,hl⟩ := (h.and_eventually ((eventually_ge_atTop N).and (eventually_ge_atTop (8*K)))).exists
  have hp := Nat.add_two_le_nth_prime n
  have hp' : 8*K ≤ nthPrime n := by change 8*K ≤ Nat.nth Nat.Prime n; omega
  have hpR : (8:ℝ)*K ≤ nthPrime n := by exact_mod_cast hp'
  exact ⟨n,hK,by exact_mod_cast (show (K:ℝ) ≤ intervalPrimeCount n by linarith only [hn,hpR])⟩

lemma pi_log_lower {q : ℕ} (hq : 64 ≤ q) :
    (q:ℝ) ≤ 4 * (q.primeCounting:ℝ) * Real.log q := by
  have hqR : (64:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q:ℝ) := by linarith
  have hlog := Real.log_pos (show 1 < (q:ℝ) by linarith)
  have hhalf := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hhalf
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by norm_num at hhalf ⊢; linarith
  have h8 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
  have hv := Real.log_le_sub_one_of_pos (show 0 < ((q:ℝ)+1)/8 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hv
  have he := Chebyshev.pi_ge q
  have he' := (div_le_iff₀ hlog).mp he
  nlinarith [mul_le_mul_of_nonneg_left hl hqpos.le]

lemma pi_square_upper : ∀ᶠ m : ℕ in atTop, (((m^2).primeCounting:ℝ) * Real.log m) ≤ 2*(m:ℝ)^2 := by
  have h : ∀ᶠ t : ℕ in atTop, (t.primeCounting:ℝ) ≤ (Real.log 4+1)*(t:ℝ)/Real.log t := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with m hm ht
  have hsq : N ≤ m^2 := le_trans hm (by nlinarith)
  have hh := hN _ hsq
  push_cast at hh
  rw [Real.log_pow] at hh
  have hl := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast (show 1 < m by omega))
  have hb := (le_div_iff₀ (show 0 < (2:ℝ)*Real.log m by positivity)).mp hh
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  nlinarith only [hb, mul_le_mul_of_nonneg_right hu (sq_nonneg (m:ℝ))]

lemma compare_scales {m q : ℕ} (hm : 32 ≤ m) (hq : 16*m ≤ q) (hu : q ≤ 32*m)
    (hc : ((m^2).primeCounting:ℝ) * Real.log m ≤ 2*(m:ℝ)^2) :
    16 * ((m^2).primeCounting:ℝ) ≤ (q:ℝ) * (q.primeCounting:ℝ) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast (show 1 < m by omega))
  have hqR : (16:ℝ)*m ≤ q := by exact_mod_cast hq
  have hsq : (q:ℝ) ≤ (m:ℝ)^2 := by
    have hle : q ≤ m^2 := by nlinarith [Nat.mul_le_mul_right m hm]
    exact_mod_cast hle
  have hlogq : Real.log q ≤ 2 * Real.log m := by
    calc
      _ ≤ Real.log ((m:ℝ)^2) := Real.log_le_log hq0 hsq
      _ = _ := by rw [Real.log_pow]; norm_num
  have hqlo := pi_log_lower (q:=q) (by omega)
  have hmain : (q:ℝ) ≤ 8 * (q.primeCounting:ℝ) * Real.log m := by
    nlinarith only [hqlo, mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg q.primeCounting)]
  apply (mul_le_mul_iff_left₀ hl).mp
  have h1 := mul_le_mul_of_nonneg_left hmain hq0.le
  have h2 := mul_self_le_mul_self (show 0 ≤ (16:ℝ)*m by positivity) hqR
  nlinarith only [hc,h1,h2]

/-- Each sufficiently late block of consecutive prime-square intervals starting at
p and ending by 32p has a member containing at least one eighth of its lower prime. -/
theorem prime_window :
    ∀ᶠ N : ℕ in atTop, ∃ i ≥ N, nthPrime i < 32*nthPrime N ∧ (1/8:ℝ)*(nthPrime i:ℝ) ≤ (intervalPrimeCount i:ℝ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (square_surplus (c:=(3/16:ℝ)) (by norm_num) (by norm_num) 0)
  filter_upwards [p_atTop.eventually_ge_atTop (max M 32), p_atTop.eventually pi_square_upper] with N hmax hu
  have hm : 32 ≤ nthPrime N := le_trans (le_max_right _ _) hmax
  obtain ⟨q,hprime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (16*nthPrime N) (by omega)
  have hqhi : q ≤ 32*nthPrime N := by omega
  let J := Nat.count Nat.Prime q
  have hJ : nthPrime J=q := Nat.nth_count hprime
  have hNJ : N < J := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    (show nthPrime N < nthPrime J by rw [hJ]; omega)
  by_contra hno
  have hb (i : ℕ) (hli : N ≤ i) (hui : i < J) : (intervalPrimeCount i:ℝ) ≤ (1/8:ℝ)*(nthPrime i:ℝ) := by
    have hpi : nthPrime i < q := hJ ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime hui)
    exact le_of_not_ge (fun h => hno ⟨i,hli,lt_of_lt_of_le hpi hqhi,h⟩)
  have hsum := bounded_sum (c:=(1/8:ℝ)) (by norm_num) N J hb J hNJ.le le_rfl
  rw [hJ] at hsum
  have hsc := compare_scales hm hlo.le hqhi hu
  have hlow := hM q (by have := le_trans (le_max_left M 32) hmax; omega)
  linarith only [hsum,hsc,hlow]

/-- An unconditional quantitative form with an arbitrary starting point. -/
theorem integer_window :
    ∀ᶠ x : ℕ in atTop, ∃ i, x < nthPrime i ∧ nthPrime i < 64*x ∧ nthPrime i ≤ 8*intervalPrimeCount i := by
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp prime_window
  filter_upwards [eventually_ge_atTop (nthPrime N₀),eventually_ge_atTop (1:ℕ)] with x hx hxpos
  obtain ⟨q,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  let N := Nat.count Nat.Prime q
  have hq : nthPrime N=q := Nat.nth_count hp
  have hn : N₀ ≤ N := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp (show nthPrime N₀ ≤ nthPrime N by rw [hq]; omega)
  obtain ⟨i,hi,hup,hc⟩ := hN N hn
  rw [hq] at hup
  have hl := p_mono hi
  rw [hq] at hl
  have hb : (nthPrime i:ℝ) ≤ (8:ℝ)*(intervalPrimeCount i:ℝ) := by linarith only [hc]
  exact ⟨i,by omega,by omega,by exact_mod_cast hb⟩

end BrocardPrimeSquares
