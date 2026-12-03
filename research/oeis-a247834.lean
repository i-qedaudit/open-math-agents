import Mathlib

/-!
# Maximal non-semiprime preprimes (OEIS A247834)

The definitions below are copied from the public Left to Solve statement by @OriRune.
The arithmetic and finite certificates use only Mathlib. The existence and effective
bounds hold for every positive class. The finite conclusions give the exact first
64 maxima and their factorizations, and the prime-cube assertion through 53.

Source: https://oeis.org/A247834
Statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a247834.lean
-/



namespace OMA.S_oeis_a247834

/-- For kind k, the least prime factor is the kth largest prime at most √m.
The two factors in a semiprime are allowed to coincide. -/
def candidates (k : ℕ) : Set ℕ :=
  {m | 1 < m ∧ ¬ m.Prime ∧
    m.minFac ≤ m.sqrt ∧
    ((Nat.primesLE m.sqrt).filter (fun p => m.minFac ≤ p)).card = k ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q}

/-- A sequence value is the greatest candidate in its one-based class. -/
def occurs (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsGreatest (candidates k) m

end OMA.S_oeis_a247834

namespace PreprimeBounds
open Finset

/-- A dyadic lower bound on the number of primes, from the binomial-coefficient
lower bound for Chebyshev's function and its upper bound by pi(x) log(x). -/
theorem count_dyadic (h : ℕ) :
    2^h ≤ h+1 + h*(2^h).primeCounting := by
  have lo := Chebyshev.psi_ge (2^h)
  have hi := Chebyshev.psi_le_primeCounting_mul_log (2^h)
  have hlog : Real.log ((2^h : ℕ) : ℝ) = (h : ℝ)*Real.log 2 := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h1 : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have extra : Real.log (((2^h : ℕ) : ℝ)+1) ≤ ((h:ℝ)+1)*Real.log 2 := by
    calc Real.log (((2^h : ℕ) : ℝ)+1) ≤ Real.log ((2:ℝ)^(h+1)) := by
          apply Real.log_le_log (by positivity)
          push_cast
          rw [pow_succ]
          linarith
      _ = ((h:ℝ)+1)*Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  rw [hlog] at hi
  have comb : ((2^h : ℕ) : ℝ)*Real.log 2 ≤
      (((h+1+h*(2^h).primeCounting : ℕ) : ℝ))*Real.log 2 := by
    push_cast
    push_cast at lo hi extra
    nlinarith [lo,hi,extra]
  exact_mod_cast (le_of_mul_le_mul_right comb (Real.log_pos (by norm_num : (1:ℝ)<2)))

/-- A non-semiprime composite is at least the cube of its least prime factor. -/
theorem minFac_cube {m : ℕ} (hm : 1 < m) (hnp : ¬m.Prime)
    (hn2 : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q) : m.minFac^3 ≤ m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u, hu⟩ := Nat.minFac_dvd m
  change m = p*u at hu
  have hu2 : 2≤u := by
    by_contra! h
    rcases (show u=0 ∨ u=1 by omega) with he|he
    · simp [he] at hu; omega
    · simp [he] at hu; exact hnp (hu ▸ hp)
  have hcomp : ¬u.Prime := fun h => hn2 ⟨p,u,hp,h,hu⟩
  have huD : u ∣ m := hu ▸ dvd_mul_left u p
  have hv : p ≤ u.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : u≠1)).two_le
    ((Nat.minFac_dvd u).trans huD)
  have hs := (Nat.pow_le_pow_left hv 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
  calc m.minFac^3 = p*p^2 := by change p^3 = _; ring
    _ ≤ p*u := Nat.mul_le_mul_left _ hs
    _ = m := hu.symm

/-- Splitting the primes below the square root at the least prime factor. -/
theorem count_le_rank_add (m k : ℕ)
    (hk : ((Nat.primesLE m.sqrt).filter fun p => m.minFac≤p).card=k) :
    m.sqrt.primeCounting ≤ k+m.minFac := by
  let s := Nat.primesLE m.sqrt
  have hsub : (s.filter fun p => ¬ m.minFac≤p) ⊆ range m.minFac := by
    intro p hp
    exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have hn : (s.filter fun p => ¬m.minFac≤p).card ≤ m.minFac := by
    simpa only [card_range] using card_le_card hsub
  have hsplit := s.card_filter_add_card_filter_not (fun p => m.minFac≤p)
  have hpos : (s.filter fun p => m.minFac≤p).card = k := hk
  rw [←Nat.primesLE_card_eq_primeCounting]
  change s.card ≤ _
  omega

end PreprimeBounds

namespace PreprimeBounds
open OMA.S_oeis_a247834

lemma power_dominates_linear (a : ℕ) (ha : 7 ≤ a) : 15*a+4 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

/-- The height bin [8^a,8^(a+1)) controls both the prime count and the least factor. -/
theorem height_bound {k m a : ℕ} (hm : m ∈ candidates k)
    (low : 8^a ≤ m.sqrt) (high : m.sqrt < 8^(a+1)) (ha : 7 ≤ a) : 4^a ≤ k := by
  obtain ⟨hm1,hnp,_,rank,hn2⟩ := hm
  have hs := minFac_cube hm1 hnp hn2
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le
    (Nat.pow_le_pow_left high 2)
  have eqs : (8^(a+1):ℕ)^2=(4^(a+1))^3 := by
    rw [←pow_mul, Nat.mul_comm (a+1) 2, pow_mul, ←pow_mul 4, Nat.mul_comm (a+1) 3, pow_mul]
    norm_num
  have hs' : m.minFac < 4^(a+1) :=
    (Nat.pow_lt_pow_iff_left (by decide)).mp (hs.trans_lt (by simpa only [eqs] using upper))
  have h8 : (2:ℕ)^(3*a)=8^a := by rw [pow_mul]; norm_num
  have cnt := count_dyadic (3*a)
  rw [h8] at cnt
  have bound := (Nat.monotone_primeCounting low).trans (count_le_rank_add m k rank)
  have hc := cnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (3*a) bound) _)
  by_contra! hk
  rw [pow_succ] at hs'
  have h8' : (8:ℕ)^a=2^a*4^a := by rw [←mul_pow]; norm_num
  rw [h8'] at hc
  have hg := Nat.mul_le_mul_right (4^a) (power_dominates_linear a ha)
  have hpos : 0 < (4:ℕ)^a := by positivity
  have last : k + m.minFac ≤ 5*4^a-1 := by omega
  have hu := Nat.mul_le_mul_left (3*a) last
  have cancel : 5*4^a-1+1=5*4^a := by omega
  nlinarith [hc, hg, hu, congrArg (3*a * ·) cancel]

def cap (k : ℕ) := max (64^7) (64*k^3)

/-- Every eligible m in class k is below an explicit cubic bound in k. -/
theorem candidate_lt_cap {k m : ℕ} (hm : m ∈ candidates k) : m < cap k := by
  let a := Nat.log 8 m.sqrt
  have hm1 := hm.1
  have hy : 0 < m.sqrt := by
    apply lt_of_lt_of_le (by decide : 0 < 1)
    apply Nat.le_sqrt'.2
    omega
  have low : 8^a ≤ m.sqrt := Nat.pow_log_le_self _ hy.ne'
  have high : m.sqrt < 8^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le
    (Nat.pow_le_pow_left high 2)
  have eqs : (8^(a+1):ℕ)^2=64^(a+1) := by
    rw [←pow_mul, Nat.mul_comm (a+1) 2, pow_mul]; norm_num
  rw [eqs] at upper
  by_cases small : a < 7
  · exact upper.trans_le ((Nat.pow_le_pow_right (by decide : 0<64) small).trans (le_max_left _ _))
  · have hk := height_bound hm low high (by omega)
    have eq' : (64:ℕ)^(a+1)=64*(4^a)^3 := by
      rw [pow_succ, ←pow_mul, Nat.mul_comm a 3, pow_mul]; ring
    rw [eq'] at upper
    exact upper.trans_le ((Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hk 3)).trans (le_max_right _ _))

theorem finite_candidates (k : ℕ) : (candidates k).Finite :=
  (Set.finite_Iio (cap k)).subset fun _ hm => candidate_lt_cap hm

theorem greatest_iff_bounded {k m : ℕ} : IsGreatest (candidates k) m ↔
    m ∈ candidates k ∧ ∀ n < cap k, n ∈ candidates k → n ≤ m := by
  constructor
  · intro h
    exact ⟨h.1, fun _ _ hn => h.2 hn⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm, fun n hn => h n (candidate_lt_cap hn) hn⟩

end PreprimeBounds

namespace PreprimeBounds
open Finset OMA.S_oeis_a247834

/-- The largest even member in class k is one less than the square of its
next prime. In particular every positive class is nonempty. -/
theorem even_member {k : ℕ} (hk : 1≤k) :
    (k.nth Nat.Prime)^2-1 ∈ candidates k := by
  let q := k.nth Nat.Prime
  have hq : q.Prime := Nat.prime_nth_prime k
  have h3 : 3≤q := by
    change 3 ≤ Nat.nth Nat.Prime k
    rw [←Nat.nth_prime_one_eq_three]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hk
  obtain ⟨t,ht⟩ := hq.odd_of_ne_two (by omega)
  have hs : 1≤q^2 := Nat.one_le_pow _ _ (by omega)
  have identity : q^2-1 = (q-1)*(q+1) := by
    have h1 := Nat.sub_add_cancel (show 1≤q by omega)
    have h2 := Nat.sub_add_cancel hs
    nlinarith [congrArg (· * (q+1)) h1]
  have hd2 : 2 ∣ q^2-1 := by
    rw [identity]
    exact dvd_mul_of_dvd_left (show 2 ∣ q-1 from ⟨t,by omega⟩) _
  have hmin := (Nat.minFac_eq_two_iff _).2 hd2
  have root : (q^2-1).sqrt=q-1 := by
    have hlow : q-1≤(q^2-1).sqrt := Nat.le_sqrt'.2 (by
      have hh := Nat.sub_add_cancel (show 1≤q by omega)
      nlinarith [congrArg (· ^ 2) hh, Nat.sub_add_cancel hs])
    have hhigh : (q^2-1).sqrt<q := Nat.sqrt_lt'.2 (by omega)
    omega
  have hnot : ¬ (q^2-1).Prime := by
    rw [identity]
    exact Nat.not_prime_mul (by omega) (by omega)
  have hm : 1 < q^2-1 := by nlinarith [Nat.sub_add_cancel hs]
  refine ⟨hm,hnot,by rw [hmin,root]; omega,?_,?_⟩
  · rw [root,hmin]
    have eqs : ((Nat.primesLE (q-1)).filter fun p => 2≤p) = Nat.primesLE (q-1) := by
      apply filter_true_of_mem
      exact fun _ hp => (Nat.mem_primesLE.mp hp).2.two_le
    rw [eqs,Nat.primesLE_card_eq_primeCounting,Nat.primeCounting_sub_one]
    exact Nat.primeCounting'_nth_eq k
  · rintro ⟨a,b,ha,hb,eqn⟩
    have h2d : 2 ∣ a*b := eqn ▸ hd2
    have ea : a=2 ∨ b=2 := by
      rcases Nat.prime_two.dvd_mul.mp h2d with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).mp h).symm
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp h).symm
    have hprod : q^2-1 = 2*(t*(q+1)) := by
      rw [identity]
      have ht' : q-1=2*t := by omega
      rw [ht']; ring
    have ht0 : 0<t := by omega
    have hne : ¬ (t*(q+1)).Prime := by
      by_cases h1 : t=1
      · subst t
        simp at ht
        rw [one_mul]
        have heven : 2∣q+1 := ⟨2, by omega⟩
        intro hprime
        have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp heven
        omega
      · exact Nat.not_prime_mul h1 (by omega)
    rcases ea with rfl|rfl
    · have h := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (eqn.symm.trans hprod)
      exact hne (h ▸ hb)
    · rw [Nat.mul_comm a 2] at eqn
      have h := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (eqn.symm.trans hprod)
      exact hne (h ▸ ha)

theorem class_has_greatest {k : ℕ} (hk : 1≤k) : ∃ m, IsGreatest (candidates k) m := by
  have fin := finite_candidates k
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image (candidates k) id fin ⟨_,even_member hk⟩
  exact ⟨m,hm,hmax⟩

end PreprimeBounds

namespace PreprimeBounds
open OMA.S_oeis_a247834

lemma growth_eight (a : ℕ) (ha : 8≤a) : 24*a+4 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

/-- In a height bin, the least factor and the class index satisfy explicit bounds. -/
theorem height_rate {m k a : ℕ} (hm : m ∈ candidates k)
    (low : 8^a ≤ m.sqrt) (high : m.sqrt < 8^(a+1)) (ha : 8 ≤ a) :
    m.minFac < 4^(a+1) ∧ 8^a ≤ 6*a*k := by
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le (Nat.pow_le_pow_left high 2)
  have eqs : (8^(a+1):ℕ)^2=(4^(a+1))^3 := by
    rw [←pow_mul, Nat.mul_comm (a+1) 2,pow_mul,←pow_mul 4,Nat.mul_comm (a+1) 3,pow_mul]; norm_num
  have hs : m.minFac < 4^(a+1) := (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mp
    ((minFac_cube hm.1 hm.2.1 hm.2.2.2.2).trans_lt (by simpa only [eqs] using upper))
  refine ⟨hs,?_⟩
  rw [pow_succ] at hs
  have h8 : (2:ℕ)^(3*a)=8^a := by rw [pow_mul]; norm_num
  have cnt := count_dyadic (3*a)
  rw [h8] at cnt
  have hpi := (Nat.monotone_primeCounting low).trans (count_le_rank_add m k hm.2.2.2.1)
  have hc := cnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (3*a) hpi) _)
  have h8' : (8:ℕ)^a=2^a*4^a := by rw [←mul_pow]; norm_num
  have hg := Nat.mul_le_mul_right (4^a) (growth_eight a (by omega))
  have hu := Nat.mul_le_mul_left (6*a) (show m.minFac+1 ≤ 4^a*4 by omega)
  have hp : 0 < (4:ℕ)^a := by positivity
  rw [h8'] at hc ⊢
  nlinarith [hc,hg,hu]

/-- An explicit bound of order k² log²(k) for all class members. -/
theorem quasiquadratic_cap {m k : ℕ} (hm : m ∈ candidates k) :
    m < max (64^8) ((48*k*Nat.log 4 k)^2) := by
  let y := m.sqrt
  let a := Nat.log 8 y
  have hm1:=hm.1
  have hy : 0<y := by
    apply lt_of_lt_of_le (by decide : 0<1)
    apply Nat.le_sqrt'.2
    omega
  have low : 8^a≤y := Nat.pow_log_le_self 8 hy.ne'
  have high : y<8^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  have upper := (Nat.sqrt_lt'.mp (Nat.lt_succ_self m.sqrt)).trans_le (Nat.pow_le_pow_left high 2)
  by_cases small : a < 8
  · have e : (8^(a+1):ℕ)^2=64^(a+1) := by rw [←pow_mul,Nat.mul_comm (a+1) 2,pow_mul]; norm_num
    rw [e] at upper
    exact upper.trans_le ((Nat.pow_le_pow_right (by decide : 0<64) small).trans (le_max_left _ _))
  have hk := height_bound hm low high (by omega)
  have al := Nat.le_log_of_pow_le (by decide : 1<4) hk
  have step := (height_rate hm low high (by omega)).2
  have e : 8^(a+1) ≤ 48*k*Nat.log 4 k := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right 8 step, Nat.mul_le_mul_left (48*k) al]
  exact upper.trans_le ((Nat.pow_le_pow_left e 2).trans (le_max_right _ _))

end PreprimeBounds

namespace PreprimeBounds
open Finset OMA.S_oeis_a247834 Filter

theorem rank_le_count {m k : ℕ} (hm : m ∈ candidates k) : k ≤ m.sqrt.primeCounting := by
  rw [←hm.2.2.2.1,←Nat.primesLE_card_eq_primeCounting]
  exact card_filter_le _ _

lemma square_le_two_pow (a : ℕ) (ha : 4≤a) : a^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    calc
      (a+1)^2 ≤ 2*a^2 := by nlinarith [Nat.mul_le_mul_left a ha]
      _ ≤ 2*2^a := Nat.mul_le_mul_left _ ih
      _ = 2^(a+1) := by rw [pow_succ,Nat.mul_comm]

/-- An explicit uniform relative-error estimate for the class index as an
approximation to the number of primes at most the square root. -/
theorem proportion_bound {m k : ℕ} (A : ℕ) (hm : m ∈ candidates k)
    (large : 8^(max 8 (24*A))+1 ≤ k) :
    k ≤ m.sqrt.primeCounting ∧ A*(m.sqrt.primeCounting-k) ≤ k := by
  let N := max 8 (24*A)
  let a := Nat.log 8 m.sqrt
  have kr := rank_le_count hm
  have ry : m.sqrt.primeCounting ≤ m.sqrt+1 := Nat.count_le Nat.Prime
  have ylow : 8^N ≤ m.sqrt := by dsimp only [N]; omega
  have alow : N ≤ a := Nat.le_log_of_pow_le (by decide : 1<8) ylow
  have ha := (le_max_left 8 (24*A)).trans alow
  have haA := (le_max_right 8 (24*A)).trans alow
  have hy : 0 < m.sqrt := lt_of_lt_of_le (by positivity : 0<(8:ℕ)^N) ylow
  have low : 8^a ≤ m.sqrt := Nat.pow_log_le_self 8 hy.ne'
  have high : m.sqrt < 8^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨hs,hk⟩ := height_rate hm low high ha
  have piup := count_le_rank_add m k hm.2.2.2.1
  have diff : m.sqrt.primeCounting-k ≤ 4^(a+1) := by omega
  have growth : 24*A*a ≤ 2^a :=
    (Nat.mul_le_mul_right a haA).trans (by simpa only [pow_two] using square_le_two_pow a (by omega))
  have hpos : 0 < 6*a := by omega
  refine ⟨kr,Nat.le_of_mul_le_mul_left ?_ hpos⟩
  calc
    6*a*(A*(m.sqrt.primeCounting-k)) ≤ 6*a*(A*4^(a+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ diff)
    _ = (24*A*a)*4^a := by rw [pow_succ]; ring
    _ ≤ 2^a*4^a := Nat.mul_le_mul_right _ growth
    _ = 8^a := by rw [←mul_pow]; norm_num
    _ ≤ 6*a*k := hk

theorem proportion_eventually (A : ℕ) : ∀ᶠ k in atTop, ∀ m ∈ candidates k,
    k ≤ m.sqrt.primeCounting ∧ A*(m.sqrt.primeCounting-k) ≤ k := by
  filter_upwards [eventually_ge_atTop (8^(max 8 (24*A))+1)] with k hk m hm
  exact proportion_bound A hm hk

end PreprimeBounds

namespace PreprimeBounds
open Filter OMA.S_oeis_a247834
open scoped Topology

/-- Every choice of one class-k member has prime count at its square root asymptotic to k. -/
theorem primeCount_ratio {f : ℕ → ℕ} (hf : ∀ᶠ k in atTop, f k ∈ candidates k) :
    Tendsto (fun k => ((f k).sqrt.primeCounting : ℝ)/(k:ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := exists_nat_gt (1/ε)
  have hAε : 1 < (A:ℝ)*ε := (div_lt_iff₀ hε).mp hA
  have hApos : 0<(A:ℝ) := (by positivity : 0<(1:ℝ)/ε).trans hA
  filter_upwards [proportion_eventually A,hf,eventually_ge_atTop 1] with k huniv hc hk
  obtain ⟨mon,err⟩ := huniv (f k) hc
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have mon' : (k:ℝ) ≤ ((f k).sqrt.primeCounting:ℝ) := by exact_mod_cast mon
  have err' : (A:ℝ)*(((f k).sqrt.primeCounting-k:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast err
  rw [Nat.cast_sub mon] at err'
  have lt' : (A:ℝ)*(((f k).sqrt.primeCounting:ℝ)-(k:ℝ)) < (A:ℝ)*(ε*k) := by
    nlinarith [mul_lt_mul_of_pos_right hAε kp]
  have gap := (mul_lt_mul_iff_right₀ hApos).mp lt'
  rw [Real.dist_eq,abs_of_nonneg (by apply sub_nonneg.mpr; exact (one_le_div kp).2 mon')]
  apply (sub_lt_iff_lt_add).2
  apply (div_lt_iff₀ kp).2
  linarith [gap]

end PreprimeBounds

namespace PreprimeBounds
open Filter OMA.S_oeis_a247834
open scoped Topology

/-- Inverting x/log(x) at infinity with explicit treatment of the logarithm. -/
lemma invert_log_estimate {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hr : Tendsto (fun k : ℕ => (k:ℝ)*Real.log (x k)/x k) atTop (𝓝 1)) :
    Tendsto (fun k => x k/((k:ℝ)*Real.log (k:ℝ))) atTop (𝓝 1) := by
  let z (k : ℕ) := (k:ℝ)*Real.log (x k)/x k
  have hl : Tendsto (fun k => Real.log (x k)) atTop atTop := Real.tendsto_log_atTop.comp hx
  have s : Tendsto (fun k => Real.log (Real.log (x k))/Real.log (x k)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hlogz : Tendsto (fun k => Real.log (z k)) atTop (𝓝 0) := by
    simpa [z,Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hr
  have einv : Tendsto (fun k => (Real.log (x k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hl
  have sz : Tendsto (fun k => Real.log (z k)/Real.log (x k)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hlogz.mul einv
  have ratio : Tendsto (fun k : ℕ => Real.log (k:ℝ)/Real.log (x k)) atTop (𝓝 1) := by
    have compos : Tendsto (fun k => 1-Real.log (Real.log (x k))/Real.log (x k) +
        Real.log (z k)/Real.log (x k)) atTop (𝓝 1) := by
      simpa only [sub_zero,add_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub s).add sz
    apply compos.congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 1),eventually_ge_atTop 2] with k hxl hk
    have hk0 : (k:ℝ)≠0 := by exact_mod_cast (by omega : k≠0)
    have hx0 : x k≠0 := by linarith
    have hl0 := (Real.log_pos hxl).ne'
    dsimp only [z]
    rw [Real.log_div (mul_ne_zero hk0 hl0) hx0,Real.log_mul hk0 hl0]
    field_simp
    ring
  have out : Tendsto (fun k : ℕ => ((k:ℝ)*Real.log (x k)/x k *
      (Real.log (k:ℝ)/Real.log (x k)))⁻¹) atTop (𝓝 1) := by
    simpa using (hr.mul ratio).inv₀ (by norm_num : (1:ℝ)*1≠0)
  apply out.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 1),eventually_ge_atTop 2] with k hxl hk
  have hk1 : (1:ℝ)<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have hl0 := (Real.log_pos hxl).ne'
  have hk0 := (show 0<(k:ℝ) by linarith).ne'
  have hkl := (Real.log_pos hk1).ne'
  have hx0 : x k ≠ 0 := by linarith
  field_simp

theorem square_root_tendsto {f : ℕ → ℕ} (hf : ∀ᶠ k in atTop, f k ∈ candidates k) :
    Tendsto (fun k => (f k).sqrt) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+1),hf] with k hk hm
  have h1 := rank_le_count hm
  have h2 : (f k).sqrt.primeCounting ≤ (f k).sqrt+1 := Nat.count_le Nat.Prime
  omega

/-- The displayed hypothesis is precisely the usual prime number theorem for π on naturals. -/
theorem root_asymptotic_of_pnt
    (pnt : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)*Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 1))
    {f : ℕ → ℕ} (hf : ∀ᶠ k in atTop, f k ∈ candidates k) :
    Tendsto (fun k => ((f k).sqrt:ℝ)/((k:ℝ)*Real.log (k:ℝ))) atTop (𝓝 1) := by
  let y (k : ℕ) := (f k).sqrt
  have ht : Tendsto y atTop atTop := square_root_tendsto hf
  apply invert_log_estimate (tendsto_natCast_atTop_atTop.comp ht)
  have v := (pnt.comp ht).div (primeCount_ratio hf) one_ne_zero
  have w : Tendsto (fun k => ((y k).primeCounting:ℝ)*Real.log (y k)/(y k) /
      (((y k).primeCounting:ℝ)/(k:ℝ))) atTop (𝓝 1) := by simpa [y,Pi.div_def,Function.comp_def] using v
  apply w.congr'
  filter_upwards [hf,eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop 2)] with k hm hk hy
  have hcnt : k≤(y k).primeCounting := rank_le_count hm
  have hp : ((y k).primeCounting:ℝ) ≠ 0 := by exact_mod_cast (by omega : (y k).primeCounting≠0)
  have hkp : (k:ℝ)≠0 := by exact_mod_cast (by omega : k≠0)
  have hyp : (y k:ℝ)≠0 := by exact_mod_cast (by omega : y k≠0)
  simp only [Function.comp_apply]
  field_simp

end PreprimeBounds

namespace PreprimeBounds
open Filter OMA.S_oeis_a247834
open scoped Topology

/-- Under the classical prime number theorem, every sequence of class members
is asymptotic to k² log² k. This includes both minima and maxima. -/
theorem class_asymptotic_of_pnt
    (pnt : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)*Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 1))
    {f : ℕ → ℕ} (hf : ∀ᶠ k in atTop, f k ∈ candidates k) :
    Tendsto (fun k => (f k:ℝ)/((k:ℝ)*Real.log (k:ℝ))^2) atTop (𝓝 1) := by
  let d (k : ℕ) := (k:ℝ)*Real.log (k:ℝ)
  let y (k : ℕ) : ℝ := (f k).sqrt
  have t : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have td : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ t
    filter_upwards [(Real.tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 1)] with k hk
    change 1 ≤ Real.log (k:ℝ) at hk
    change (k:ℝ) ≤ (k:ℝ)*Real.log (k:ℝ)
    exact le_mul_of_one_le_right (Nat.cast_nonneg k) hk
  have roots : Tendsto (fun k => y k/d k) atTop (𝓝 1) := root_asymptotic_of_pnt pnt hf
  have oneover : Tendsto (fun k => (d k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp td
  have raised : Tendsto (fun k => (y k+1)/d k) atTop (𝓝 1) := by
    simpa only [add_div,one_div,add_zero] using roots.add oneover
  have l : Tendsto (fun k => (y k/d k)^2) atTop (𝓝 1) := by simpa using roots.pow 2
  have h : Tendsto (fun k => ((y k+1)/d k)^2) atTop (𝓝 1) := by simpa using raised.pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l h
  · intro k
    dsimp only
    rw [div_pow]
    have a : (y k)^2 ≤ (f k:ℝ) := by dsimp only [y]; exact_mod_cast (Nat.sqrt_le' (f k))
    exact div_le_div_of_nonneg_right a (sq_nonneg _)
  · intro k
    dsimp only
    rw [div_pow]
    have a : (f k:ℝ) ≤ (y k+1)^2 := by dsimp only [y]; exact_mod_cast (Nat.lt_succ_sqrt' (f k)).le
    exact div_le_div_of_nonneg_right a (sq_nonneg _)

end PreprimeBounds

namespace PreprimeBounds

/-- A structurally recursive presentation of Mathlib's odd trial division.
The zero-fuel branch is exact; concrete certificates finish before reaching it. -/
def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | f+1, k =>
    if n<k*k then n else if n%k=0 then k else trial n f (k+2)

lemma trial_eq (n f k : ℕ) : trial n f k = Nat.minFacAux n k := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    rw [trial, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero, ih]

def least (n : ℕ) := if n%2=0 then 2 else trial n n 3

lemma least_eq (n : ℕ) : least n=n.minFac := by
  simp only [least,Nat.minFac,Nat.dvd_iff_mod_eq_zero,trial_eq]

def primeB (n : ℕ) : Bool := decide (2≤n ∧ least n=n)

@[simp] lemma primeB_iff (n : ℕ) : primeB n=true ↔ n.Prime := by
  simp only [primeB,decide_eq_true_eq,least_eq,←Nat.prime_def_minFac]

end PreprimeBounds

namespace PreprimeBounds
set_option maxHeartbeats 0
set_option maxRecDepth 16000
open Finset OMA.S_oeis_a247834

lemma segment_le_rank {m k lo hi : ℕ} (hm : m ∈ candidates k)
    (hs : m.minFac ≤ lo) (hh : hi ≤ m.sqrt) :
    ((Icc lo hi).filter Nat.Prime).card ≤ k := by
  rw [←hm.2.2.2.1]
  apply card_le_card
  intro p hp
  obtain ⟨hmem,prime⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_Icc.mp hmem
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b.trans hh, prime⟩, hs.trans a⟩

private theorem primesIn (lo hi : ℕ) (xs : List ℕ)
    (nd : xs.Nodup) (enough : 64 < xs.length)
    (valid : xs.all (fun p => primeB p && decide (lo≤p ∧ p≤hi)) = true) :
    64 < ((Icc lo hi).filter Nat.Prime).card := by
  have sub : xs.toFinset ⊆ (Icc lo hi).filter Nat.Prime := by
    intro p hp
    have row := List.all_eq_true.mp valid p (List.mem_toFinset.mp hp)
    simp only [Bool.and_eq_true, primeB_iff, decide_eq_true_eq] at row
    obtain ⟨pr,hl,hh⟩ := row
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hh⟩,pr⟩
  exact enough.trans_le ((List.toFinset_card_of_nodup nd) ▸ card_le_card sub)

private def primes512 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953]
private theorem many512 : 64 < ((Icc 512 1100).filter Nat.Prime).card :=
  primesIn _ _ primes512 (by decide +kernel) (by decide) (by decide +kernel)

private def primes4096 : List ℕ := [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651]
private theorem many4096 : 64 < ((Icc 4096 5000).filter Nat.Prime).card :=
  primesIn _ _ primes4096 (by decide +kernel) (by decide) (by decide +kernel)

private def primes16384 : List ℕ := [16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033]
private theorem many16384 : 64 < ((Icc 16384 17300).filter Nat.Prime).card :=
  primesIn _ _ primes16384 (by decide +kernel) (by decide) (by decide +kernel)

private def primes128 : List ℕ := [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
private theorem many128 : 64 < ((Icc 128 503).filter Nat.Prime).card :=
  primesIn _ _ primes128 (by decide +kernel) (by decide) (by decide +kernel)

/-- A practical bound for checking the first 64 classes, with four small prime counts. -/
theorem first64_cap {m k : ℕ} (hm : m ∈ candidates k) (hk : k≤64) : m < 503^2 := by
  have capK := candidate_lt_cap hm
  have hc : cap k ≤ 64^7 := by
    apply max_le le_rfl
    exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hk 3)).trans (by decide)
  have hmU := capK.trans_le hc
  have hs := minFac_cube hm.1 hm.2.1 hm.2.2.2.2
  have hsmax : m.minFac < 16384 :=
    (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mp (hs.trans_lt hmU)
  have cut (a b c : ℕ) (cnt : 64 < ((Icc a b).filter Nat.Prime).card)
      (large : c≤ m.minFac) (upper : m.minFac≤a) (gap : b^2 ≤ c^3) : False := by
    have hyp := (gap.trans (Nat.pow_le_pow_left large 3)).trans hs
    exact (not_lt_of_ge hk) (cnt.trans_le (segment_le_rank hm upper (Nat.le_sqrt'.2 hyp)))
  have small : m.minFac ≤ 128 := by
    by_contra! h
    by_cases a : m.minFac≤512
    · exact cut 512 1100 128 many512 h.le a (by decide)
    by_cases b : m.minFac≤4096
    · exact cut 4096 5000 512 many4096 (by omega) b (by decide)
    exact cut 16384 17300 4096 many16384 (by omega) hsmax.le (by decide)
  apply Nat.sqrt_lt'.mp
  by_contra! large
  have bad := segment_le_rank (lo:=128) hm small large
  have cnt := many128
  omega

end PreprimeBounds

namespace PreprimeBounds
open Finset OMA.S_oeis_a247834

theorem rank_eq {m : ℕ} (h : m.minFac≤ m.sqrt) :
    ((Nat.primesLE m.sqrt).filter fun p => m.minFac≤p).card =
      m.sqrt.primeCounting-(m.minFac-1).primeCounting := by
  let s := Nat.primesLE m.sqrt
  have left : (s.filter fun p => ¬ m.minFac≤p) = Nat.primesBelow m.minFac := by
    ext p
    simp only [s,mem_filter,Nat.mem_primesLE,Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_,hp⟩,hn⟩
      exact ⟨lt_of_not_ge hn,hp⟩
    · rintro ⟨hn,hp⟩
      exact ⟨⟨hn.le.trans h,hp⟩,not_le.mpr hn⟩
  have both := s.card_filter_add_card_filter_not (fun p => m.minFac≤p)
  rw [left,Nat.primesBelow_card_eq_primeCounting'] at both
  rw [Nat.primeCounting_sub_one]
  change (s.filter _).card = m.sqrt.primeCounting - m.minFac.primeCounting'
  have right : s.card = m.sqrt.primeCounting := Nat.primesLE_card_eq_primeCounting _
  omega

theorem semiprime_iff {m : ℕ} (hm : 1 < m) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m=p*q) ↔ (m/m.minFac).Prime := by
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    have hd : (p*q).minFac.Prime := Nat.minFac_prime (by
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      nlinarith)
    rcases hd.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hd hp).mp h,Nat.mul_div_cancel_left _ hp.pos]
      exact hq
    · rw [(Nat.prime_dvd_prime_iff_eq hd hq).mp h,Nat.mul_div_cancel _ hq.pos]
      exact hp
  · intro h
    exact ⟨m.minFac,m/m.minFac,Nat.minFac_prime (by omega), h, by
      rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.minFac_dvd _)]⟩

def code (count : ℕ → ℕ) (m : ℕ) : ℕ :=
  let p := least m
  let y := m.sqrt
  if 1 < m ∧ p ≤ y ∧ ¬primeB (m/p)=true then count y - count (p-1) else 0

theorem code_iff {m k : ℕ} {count : ℕ → ℕ}
    (hc : ∀ n < 503, count n = n.primeCounting)
    (small : m<503^2) (hk : 0<k) : code count m=k ↔ m ∈ candidates k := by
  have y := Nat.sqrt_lt'.2 small
  unfold code
  simp only [least_eq,primeB_iff]
  split_ifs with h
  · obtain ⟨hm,hmn,hs⟩ := h
    have hnp : ¬ m.Prime := by
      intro hp
      have hlt := Nat.sqrt_lt_self hm
      rw [hp.minFac_eq] at hmn
      omega
    rw [hc _ y, hc _ (by omega), ←rank_eq hmn]
    constructor
    · intro eq
      exact ⟨hm,hnp,hmn,eq,fun hh => hs ((semiprime_iff hm).1 hh)⟩
    · exact fun hh => hh.2.2.2.1
  · constructor
    · omega
    · rintro ⟨hm,_,hs,_,hn⟩
      exact False.elim (h ⟨hm,hs,fun hq => hn ((semiprime_iff hm).2 hq)⟩)

end PreprimeBounds

namespace PreprimeBounds
open OMA.S_oeis_a247834
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def primesUpTo : Array ℕ := #[0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95]
def counts (n : ℕ) := (primesUpTo[n]?).getD 0
def values : Array ℕ := #[0, 8, 45, 125, 343, 325, 833, 1331, 1573, 2197, 2057, 3211, 3289, 4913, 4901, 6859, 6647, 8303, 10051, 10469, 11191, 12167, 15341, 16399, 17081, 18259, 22103, 24389, 26071, 29791, 27347, 31117, 35557, 36163, 36859, 39401, 42439, 50653, 50933, 52111, 56129, 56699, 62197, 68921, 72283, 71299, 75809, 79507, 79007, 86903, 94987, 93869, 103823, 109091, 117077, 119239, 120787, 123883, 132023, 134749, 139019, 148877, 148003, 156839, 165731]
def value (k : ℕ) := (values[k]?).getD 0

theorem counts_correct (n : ℕ) (hn : n < 503) : counts n = n.primeCounting := by
  have checked : ∀ i : Fin 502, counts (i.val+1) =
      counts i.val + if primeB (i.val+1) then 1 else 0 := by decide +kernel
  induction n with
  | zero => decide
  | succ n ih =>
    have step := checked ⟨n,by omega⟩
    dsimp only at step
    have prev := ih (by omega)
    rw [prev] at step
    simpa only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, primeB_iff] using step

end PreprimeBounds

namespace PreprimeBounds
open OMA.S_oeis_a247834
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def edges : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]
def edge (j : ℕ) := (edges[j]?).getD 0

theorem edge_correct (j : Fin 83) :
    edge j.val < 503 ∧ counts (edge j.val) = j.val+1 := by decide +revert +kernel

def lower (k p : ℕ) := max (p^2) (value k / p + 1)
def upper (k p : ℕ) := ((edge (counts (p-1)+k))^2-1)/p + 1

def noLarger (k p : ℕ) : Bool :=
  !primeB p || (List.range (upper k p - lower k p)).all
    (fun d => decide (code counts (p*(lower k p+d)) ≠ k))

def checkedK (k : ℕ) : Bool := (List.range 64).all (noLarger k)

theorem member_index {m k : ℕ} (hm : m ∈ candidates k) (hk : k≤64) :
    m.minFac < 64 ∧ m < (edge (counts (m.minFac-1)+k))^2 := by
  let p := m.minFac
  have small := first64_cap hm hk
  have cube := minFac_cube hm.1 hm.2.1 hm.2.2.2.2
  have ps : p < 64 := (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mp
    (cube.trans_lt (small.trans_le (by decide : 503^2 ≤ 64^3)))
  have pc : counts (p-1) ≤ 18 := by
    rw [counts_correct _ (by omega)]
    have t := Nat.monotone_primeCounting (show p-1 ≤ 62 by omega)
    exact t.trans (show (62:ℕ).primeCounting ≤ 18 by rw [← counts_correct 62 (by decide)]; decide +kernel)
  have ec := edge_correct ⟨counts (p-1)+k,by omega⟩
  dsimp only at ec
  have he := counts_correct _ ec.1
  have rank := hm.2.2.2.1
  rw [rank_eq hm.2.2.1] at rank
  have pp := Nat.monotone_primeCounting (show p-1 ≤ m.sqrt by have h := hm.2.2.1; dsimp [p]; omega)
  have fixed := counts_correct (p-1) (by omega)
  change m.sqrt.primeCounting-(p-1).primeCounting=k at rank
  refine ⟨ps,Nat.sqrt_lt'.mp ?_⟩
  by_contra! bad
  have other := Nat.monotone_primeCounting bad
  change (edge (counts (p-1)+k)).primeCounting ≤ m.sqrt.primeCounting at other
  omega

theorem max_of_check {k : ℕ} (hk : 1≤k) (hk64 : k≤64)
    (mem : code counts (value k)=k ∧ value k < 503^2) (test : checkedK k = true) :
    IsGreatest (candidates k) (value k) := by
  refine ⟨(code_iff counts_correct mem.2 hk).1 mem.1, ?_⟩
  intro n hn
  by_contra! greater
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by have h := hn.1; omega)
  obtain ⟨ps,nt⟩ := member_index hn hk64
  change n < (edge (counts (p-1)+k))^2 at nt
  have np := (code_iff counts_correct (first64_cap hn hk64) hk).2 hn
  obtain ⟨u,hu⟩ := Nat.minFac_dvd n
  change n=p*u at hu
  have cube := minFac_cube hn.1 hn.2.1 hn.2.2.2.2
  change p^3 ≤ n at cube
  have lo : lower k p ≤ u := by
    apply max_le
    · have eqp : p^3=p*p^2 := by ring
      rw [eqp,hu] at cube
      exact Nat.le_of_mul_le_mul_left cube hp.pos
    · exact (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa only [hu,Nat.mul_comm u p] using greater)
  have hi : u < upper k p := by
    have ule := Nat.div_le_div_right (c:=p) (show n ≤ (edge (counts (p-1)+k))^2-1 by omega)
    rw [hu,Nat.mul_div_cancel_left _ hp.pos] at ule
    exact Nat.lt_succ_of_le ule
  have row := List.all_eq_true.mp test p (List.mem_range.mpr ps)
  have hprime : primeB p=true := (primeB_iff p).2 hp
  simp only [noLarger,hprime,Bool.not_true,Bool.false_or] at row
  have a := List.all_eq_true.mp row (u-lower k p) (List.mem_range.mpr (by omega))
  have qq : lower k p+(u-lower k p)=u := by omega
  simp only [qq,←hu,np,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true] at a

end PreprimeBounds

namespace PreprimeBounds
open OMA.S_oeis_a247834
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def threePrimes (n : ℕ) : Bool :=
  let p := least n
  let q := least (n/p)
  let r := n/p/q
  primeB p && primeB q && primeB r && decide (p ≤ q ∧ q ≤ r ∧ n=p*q*r)

def verifiedK (k : ℕ) : Bool :=
  checkedK k && decide (code counts (value k)=k ∧ value k<503^2) && threePrimes (value k)

def verifiedRange (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → verifiedK k = true

theorem certifyBand (start len : ℕ) (h : (List.range len).all (fun i => verifiedK (start+i))=true) :
    verifiedRange start (start+len) := by
  intro k lo hi
  have a := List.all_eq_true.mp h (k-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using a

theorem joinBands {a b c : ℕ} (h : verifiedRange a b) (g : verifiedRange b c) : verifiedRange a c := by
  intro k lo hi
  by_cases hm : k < b
  · exact h k lo hm
  · exact g k (by omega) hi

end PreprimeBounds

namespace PreprimeBounds
set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem certBand0 : verifiedRange 1 9 :=
  certifyBand 1 8 (by decide +kernel)

theorem certBand1 : verifiedRange 9 17 :=
  certifyBand 9 8 (by decide +kernel)

theorem certBand2 : verifiedRange 17 25 :=
  certifyBand 17 8 (by decide +kernel)

theorem certBand3 : verifiedRange 25 33 :=
  certifyBand 25 8 (by decide +kernel)

theorem certBand4 : verifiedRange 33 41 :=
  certifyBand 33 8 (by decide +kernel)

theorem certBand5 : verifiedRange 41 49 :=
  certifyBand 41 8 (by decide +kernel)

theorem certBand6 : verifiedRange 49 57 :=
  certifyBand 49 8 (by decide +kernel)

theorem certBand7 : verifiedRange 57 65 :=
  certifyBand 57 8 (by decide +kernel)

theorem allBands : verifiedRange 1 65 :=
  joinBands (joinBands (joinBands certBand0 certBand1) (joinBands certBand2 certBand3))
    (joinBands (joinBands certBand4 certBand5) (joinBands certBand6 certBand7))
end PreprimeBounds

namespace PreprimeBounds
open OMA.S_oeis_a247834
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem greatest_first64 {k : ℕ} (hk : 1≤k) (hend : k≤64) : IsGreatest (candidates k) (value k) := by
  have hc := allBands k hk (by omega)
  simp only [verifiedK,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact max_of_check hk hend hc.1.2 hc.1.1

theorem triple_first64 {k m : ℕ} (hk : 1≤k) (hend : k≤64) (hg : IsGreatest (candidates k) m) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧ m=p*q*r := by
  have eq : m=value k := hg.unique (greatest_first64 hk hend)
  subst m
  have hc := allBands k hk (by omega)
  simp only [verifiedK,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := hc.2
  simp only [threePrimes,Bool.and_eq_true,primeB_iff,decide_eq_true_eq] at hd
  exact ⟨_,_,_,hd.1.1.1,hd.1.1.2,hd.1.2,hd.2⟩

theorem no_three_cube : ¬ occurs (3^3) := by
  rintro ⟨k,hk,hg⟩
  have codeCube := (code_iff (m:=3^3) counts_correct (by decide) hk).2 hg.1
  have key : code counts (3^3) = 2 := by decide +kernel
  have eq : k=2 := codeCube.symm.trans key
  rw [eq] at hg
  have h := hg.2 (greatest_first64 (k:=2) (by decide) (by decide)).1
  have val : value 2=45 := by decide +kernel
  rw [val] at h
  exact (by decide : ¬ (45≤3^3)) h

def cubeWitnesses : Array ℕ := #[0, 0, 1, 0, 0, 3, 0, 4, 0, 0, 0, 7, 0, 9, 0, 0, 0, 13, 0, 15, 0, 0, 0, 21, 0, 0, 0, 0, 0, 27, 0, 29, 0, 0, 0, 0, 0, 37, 0, 0, 0, 43, 0, 47, 0, 0, 0, 52, 0, 0, 0, 0, 0, 61]
def cubeWitness (p : ℕ) := (cubeWitnesses[p]?).getD 0

theorem smallCubeTable (i : Fin 54) : primeB i.val = true → i.val≠3 →
    1≤cubeWitness i.val ∧ cubeWitness i.val≤64 ∧ value (cubeWitness i.val)=i.val^3 := by
  decide +revert +kernel

theorem cubes_through_53 {p : ℕ} (hp : p.Prime) (hl : p≤53) : occurs (p^3) ↔ p≠3 := by
  constructor
  · rintro ho rfl
    exact no_three_cube ho
  · intro hn
    obtain ⟨lo,hi,eq⟩ := smallCubeTable ⟨p,by omega⟩ ((primeB_iff p).2 hp) hn
    exact ⟨cubeWitness p,lo,eq ▸ greatest_first64 lo hi⟩

end PreprimeBounds

#print axioms PreprimeBounds.class_has_greatest

#print axioms PreprimeBounds.quasiquadratic_cap

#print axioms PreprimeBounds.primeCount_ratio

#print axioms PreprimeBounds.greatest_first64

#print axioms PreprimeBounds.triple_first64

#print axioms PreprimeBounds.cubes_through_53

#print axioms PreprimeBounds.class_asymptotic_of_pnt
