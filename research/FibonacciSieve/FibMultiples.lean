import FibLocal
import FibMaximal

namespace FibSieve
open Nat Finset Filter
open scoped Topology

/-- The least common multiple used in the A292794 conjecture. -/
def fibLcm (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm Nat.fib

theorem fibLcm_pos (n : ℕ) : 0 < fibLcm n := Nat.pos_of_ne_zero
  (Finset.lcm_ne_zero_iff.mpr fun _ hi => (Nat.fib_pos.mpr (Finset.mem_Icc.mp hi).1).ne')

noncomputable def nextPrime (n : ℕ) := Nat.find (Nat.exists_infinite_primes (n+1))

theorem nextPrime_spec (n : ℕ) : n+1 ≤ nextPrime n ∧ (nextPrime n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (n+1))

theorem prime_below_next {q n : ℕ} (pq : q.Prime) (less : q < nextPrime n) : q ≤ n := by
  by_contra! small
  have h : nextPrime n ≤ q := Nat.find_min' _ ⟨by omega,pq⟩
  omega

theorem fibLcm_coprime_next (n : ℕ) : (fibLcm n).Coprime (fib (nextPrime n)) := by
  apply Nat.Coprime.of_dvd_left ((Finset.Icc 1 n).lcm_dvd_prod fib)
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hi
  obtain ⟨large,prime⟩ := nextPrime_spec n
  have no : ¬nextPrime n ∣ i := by
    intro dv
    have bound := Nat.le_of_dvd (show 0 < i from lo) dv
    omega
  change Nat.gcd (fib i) (fib (nextPrime n)) = 1
  rw [←fib_gcd,(prime.coprime_iff_not_dvd.mpr no).symm.gcd_eq_one,fib_one]

private theorem small_divisor {n a : ℕ} (hn : 4 ≤ n) (ma : maximal a) (lt : a < nextPrime n) :
    ∃ d, 3 ≤ d ∧ d ≤ n ∧ d ∣ a := by
  rcases maximal_basis ma with pp | ⟨e,he,rfl⟩ | ⟨q,pq,bq,rfl⟩ | ⟨q,r,pq,_,bq,_,_,_,rfl⟩
  · exact ⟨a,ma.1,prime_below_next pp lt,dvd_rfl⟩
  · exact ⟨4,by decide,hn,pow_dvd_pow 2 he⟩
  · exact ⟨q,by omega,prime_below_next pq (by omega),dvd_mul_left q 2⟩
  · have qle := Nat.le_of_dvd (by have := ma.1; omega : 0<q*r) (dvd_mul_right q r)
    exact ⟨q,by omega,prime_below_next pq (by omega),dvd_mul_right q r⟩

theorem no_early_hit {n t x : ℕ} (hn : 4 ≤ n) (ht : 3 ≤ t) (lt : t < nextPrime n)
    (div : fibLcm n ∣ x) : ¬hit t x := by
  intro h
  obtain ⟨a,ma,inc⟩ := covered_by_maximal ht
  obtain ⟨q,e,_⟩ := (inclusion ma.1 ht).mp inc
  have ale := Nat.le_of_dvd (by omega : 0<t) (show a ∣ t from ⟨q,e⟩)
  obtain ⟨d,dlo,dhi,da⟩ := small_divisor hn ma (by omega)
  have dM : fib d ∣ fibLcm n := Finset.dvd_lcm (f:=fib) (Finset.mem_Icc.mpr ⟨by omega,dhi⟩)
  have co := joint_coprime ma.1 div (inc x h)
  have eq := Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd dM (fib_dvd _ _ da) : fib d ∣ 1)
  have big := Nat.fib_mono dlo
  rw [show fib 3=2 by decide] at big
  omega

theorem multiple_mean {M : ℕ} (hM : 0<M) : HasDensity (fun x => M ∣ x) (1/(M:ℝ)) := by
  apply mean_congr (mean_residue hM 0)
  exact fun x => congrArg mark (propext (Nat.modEq_zero_iff_dvd (a:=x) (n:=M)))

theorem forced_loss {M p : ℕ} (hM : 0<M) (hp : 3 ≤ p) (co : M.Coprime (fib p)) :
    localDensity (multiples M hM) ≤ 1/(M:ℝ) - 1/((M:ℝ)*fib p) := by
  have H := mean_residue_pair hM (fib_pos.mpr (by omega : 0<p)) co 0 (fib (p-1))
  apply mean_order (local_mean (multiples M hM)) (mean_sub (multiple_mean hM) H)
  intro x
  simp only [multiple_test,←mark_and,Nat.modEq_zero_iff_dvd]
  change mark (M ∣ x ∧ survives x) ≤ mark (M ∣ x) - mark (M ∣ x ∧ hit p x)
  by_cases dv : M ∣ x <;> by_cases ok : survives x <;> by_cases bad : hit p x
  all_goals first | exact False.elim (ok p hp bad) | simp [mark,dv,ok,bad]

/-- Limiting rejected proportion among multiples of the n-th Fibonacci LCM. -/
noncomputable def relativeMiss (n : ℕ) : ℝ :=
  1 - (fibLcm n : ℝ) * localDensity (multiples (fibLcm n) (fibLcm_pos n))

theorem relative_frequency (n : ℕ) :
    Tendsto (fun N => average (fun x => mark (fibLcm n ∣ x ∧ ¬survives x)) N /
      average (fun x => mark (fibLcm n ∣ x)) N) atTop (𝓝 (relativeMiss n)) := by
  let M := fibLcm n
  have hM := fibLcm_pos n
  let c := multiples M hM
  have nonzero : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have H : HasDensity (fun x => M ∣ x ∧ ¬survives x) (1/(M:ℝ)-localDensity c) := by
    apply mean_congr (mean_sub (multiple_mean hM) (local_mean c))
    intro x
    change mark (M ∣ x) - mark (c.test x ∧ survives x) = mark (M ∣ x ∧ ¬survives x)
    simp only [c,multiple_test]
    by_cases dv : M ∣ x <;> by_cases ok : survives x <;> simp [mark,dv,ok]
  have eq : (1/(M:ℝ)-localDensity c)/(1/(M:ℝ)) = relativeMiss n := by
    change _ = 1-(M:ℝ)*localDensity c
    field_simp
  rw [←eq]
  exact H.div (multiple_mean hM) (one_div_ne_zero nonzero)

noncomputable def tally (P : ℕ → Prop) (N : ℕ) : ℕ :=
  open Classical in ((range N).filter P).card

private theorem indicator_sum (P : ℕ → Prop) (N : ℕ) :
    ∑ x ∈ range N, mark (P x) = (tally P N : ℝ) := by
  classical
  rw [count_mark,Nat.count_eq_card_filter_range]
  rfl

/-- Ratio of actual counts, using the original membership predicate. -/
theorem relative_counts (n : ℕ) :
    Tendsto (fun N => (tally (fun x => fibLcm n ∣ x ∧ ¬InA292794 x) N : ℝ) /
      tally (fun x => fibLcm n ∣ x) N) atTop (𝓝 (relativeMiss n)) := by
  apply (relative_frequency n).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have nz : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [average,indicator_sum,survives_original,div_div_div_cancel_right₀ nz]

theorem relative_bounds {n : ℕ} (hn : 4 ≤ n) :
    1/(fib (nextPrime n):ℝ) ≤ relativeMiss n ∧ relativeMiss n ≤ 3/(fib (nextPrime n):ℝ) := by
  let M := fibLcm n
  let p := nextPrime n
  have hM := fibLcm_pos n
  have hp : 3 ≤ p := by have := (nextPrime_spec n).1; dsimp [p]; omega
  have pos : (0:ℝ)<M := by exact_mod_cast hM
  have l := loss_from hM hp (fun _ ht lt _ div => no_early_hit hn ht lt div)
  have u := forced_loss hM hp (fibLcm_coprime_next n)
  have simplify (k : ℝ) : (M:ℝ)*(1/(M:ℝ)-k/((M:ℝ)*fib p)) = 1-k/(fib p:ℝ) := by
    field_simp
  have A := mul_le_mul_of_nonneg_left l pos.le
  have B := mul_le_mul_of_nonneg_left u pos.le
  change (M:ℝ)*(1/(M:ℝ)-3/((M:ℝ)*fib p)) ≤ _ at A
  change _ ≤ (M:ℝ)*(1/(M:ℝ)-1/((M:ℝ)*fib p)) at B
  rw [simplify] at A B
  change 1/(fib p:ℝ) ≤ 1-(M:ℝ)*_ ∧ 1-(M:ℝ)*_ ≤ 3/(fib p:ℝ)
  constructor <;> linarith

theorem relative_vanishes : Tendsto relativeMiss atTop (𝓝 0) := by
  have big : Tendsto (fun n => fib (nextPrime n)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop B] with n hn
    have := (nextPrime_spec n).1
    have := Nat.le_fib_add_one (nextPrime n)
    omega
  apply squeeze_zero' _ _ ((tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).comp big)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact (by positivity : (0:ℝ) ≤ 1/(fib (nextPrime n):ℝ)).trans (relative_bounds hn).1
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact (relative_bounds hn).2

end FibSieve
