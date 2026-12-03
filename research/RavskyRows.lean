import RavskyWindows

/-! A large square containing no coprime pair has a row with almost as many
distinct prime factors as there are columns. -/

namespace RavskyRows

open Finset
open scoped BigOperators
open RavskyWindows Filter

/-- Number of multiples of a modulus along a finite progression of coprime step. -/
theorem progression_hits (a t p R : ℕ) (cp : p.Coprime t) :
    ((range R).filter (fun i => p ∣ a+t*i)).card ≤ R/p+1 := by
  classical
  rw [←card_range (R/p+1)]
  apply card_le_card_of_injOn (fun i : ℕ => i/p)
  · intro i hi
    have lt := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le))
  · intro i hi j hj eq
    have ci := (mem_filter.mp hi).2
    have cj := (mem_filter.mp hj).2
    have mod := Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a (ci.modEq_zero_nat.trans cj.zero_modEq_nat))
    change i%p=j%p at mod
    change i/p=j/p at eq
    have di := Nat.mod_add_div i p
    have dj := Nat.mod_add_div j p
    rw [mod,eq] at di
    omega

/-- The primes in the indicated set pay for the columns left after allowing
one column for every prime divisor of the row. -/
theorem row_cover {m b h : ℕ} (mp : 0 < m) (covered : ∀ j : Fin h, ¬m.Coprime (b+j.val)) :
    (h:ℝ) ≤ m.primeFactors.card +
      (h:ℝ)*∑ p ∈ m.primeFactors.filter (·≤h), (p:ℝ)⁻¹ := by
  classical
  let hits (p : ℕ) := (range h).filter (fun j => p ∣ b+j)
  have all : range h ⊆ m.primeFactors.biUnion hits := by
    intro j hj
    obtain ⟨p,pp,pm,pj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (covered ⟨j,mem_range.mp hj⟩)
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pm,mp.ne'⟩,mem_filter.mpr ⟨hj,pj⟩⟩
  have count : h ≤ ∑ p ∈ m.primeFactors, (hits p).card := by
    simpa using (card_le_card all).trans card_biUnion_le
  have each (p : ℕ) (hp : p∈m.primeFactors) :
      ((hits p).card:ℝ) ≤ 1+(if p≤h then (h:ℝ)*(p:ℝ)⁻¹ else 0) := by
    have ca : (hits p).card ≤ h/p+1 := by simpa [hits] using progression_hits b 1 p h (by simp)
    by_cases ph : p≤h
    · have cb : ((h/p:ℕ):ℝ) ≤ (h:ℝ)/p := Nat.cast_div_le
      have ra : ((hits p).card:ℝ) ≤ (h/p:ℕ) + (1:ℝ) := by exact_mod_cast ca
      simpa [ph,div_eq_mul_inv,add_comm] using
        (show ((hits p).card:ℝ) ≤ (h:ℝ)/p + 1 by exact ra.trans (by linarith))
    · simp only [if_neg ph,add_zero]
      exact_mod_cast (by simpa [Nat.div_eq_of_lt (lt_of_not_ge ph)] using ca : (hits p).card≤1)
  calc
    _ ≤ ∑ p ∈ m.primeFactors, ((hits p).card:ℝ) := by exact_mod_cast count
    _ ≤ _ := (sum_le_sum each).trans_eq (by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul, mul_one,Finset.mul_sum,Finset.sum_filter])

private noncomputable def primes (K h : ℕ) := h.primesLE.filter (K<·)

private noncomputable def cost (K h m : ℕ) := ∑ p ∈ primes K h, if p∣m then (p:ℝ)⁻¹ else 0

private theorem cost_row {m K h : ℕ} (mp : 0 < m) (avoid : ∀ p ∈ m.primeFactors, K<p) :
    (∑ p ∈ m.primeFactors.filter (·≤h), (p:ℝ)⁻¹) = cost K h m := by
  classical
  have eq : m.primeFactors.filter (·≤h) = (primes K h).filter (·∣m) := by
    ext p
    simp only [primes,mem_filter,Nat.mem_primeFactors,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨pp,pm,_⟩,ph⟩
      exact ⟨⟨⟨ph,pp⟩,avoid p (Nat.mem_primeFactors.mpr ⟨pp,pm,mp.ne'⟩)⟩,pm⟩
    · rintro ⟨⟨⟨ph,pp⟩,_⟩,pm⟩
      exact ⟨⟨pp,pm,mp.ne'⟩,ph⟩
  rw [eq,Finset.sum_filter,cost]

private theorem square_tail (K h : ℕ) (Kp : 0<K) :
    (∑ p ∈ primes K h, (p:ℝ)⁻¹*(p:ℝ)⁻¹) ≤ (K:ℝ)⁻¹ := by
  classical
  have bound (z : ℕ) : (∑ p ∈ Ioc K (K+z), (p:ℝ)⁻¹*(p:ℝ)⁻¹) ≤
      (K:ℝ)⁻¹-((K+z:ℕ):ℝ)⁻¹ := by
    induction z with
    | zero => simp
    | succ z ih =>
      have step (x : ℝ) (xp : 0<x) : (x+1)⁻¹*(x+1)⁻¹ ≤ x⁻¹-(x+1)⁻¹ := by
        have sp : 0<x+1 := by linarith
        field_simp
        nlinarith
      rw [Nat.add_succ,Finset.sum_Ioc_succ_top (Nat.le_add_right K z)]
      push_cast at *
      linarith [step (K+z) (by positivity)]
  have sub : primes K h ⊆ Ioc K (K+(h-K)) := by
    intro p hp
    obtain ⟨ph,pk⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨pk,(Nat.mem_primesLE.mp ph).1.trans (by omega)⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((bound (h-K)).trans (sub_le_self _ (by positivity)))

private theorem harmonic_bound (K h : ℕ) :
    (∑ p ∈ primes K h, (p:ℝ)⁻¹) ≤ 1+Real.log h := by
  have sub : primes K h ⊆ Icc 1 h := by
    intro p hp
    have spec := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨spec.2.one_le,spec.1⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log h)

/-- Total reciprocal-prime cost along R rows with factorial step. -/
private theorem progression_cost (a K h R : ℕ) (Kp : 0<K) :
    (∑ i ∈ range R, cost K h (a+K.factorial*i)) ≤
    (R:ℝ)*(K:ℝ)⁻¹+(1+Real.log h) := by
  classical
  unfold cost
  rw [sum_comm]
  have each (p : ℕ) (hp : p∈primes K h) :
      (∑ i ∈ range R, if p∣a+K.factorial*i then (p:ℝ)⁻¹ else 0) ≤
      R*((p:ℝ)⁻¹*(p:ℝ)⁻¹)+(p:ℝ)⁻¹ := by
    obtain ⟨ph,pk⟩ := mem_filter.mp hp
    have prime := (Nat.mem_primesLE.mp ph).2
    have cp : p.Coprime K.factorial :=
      prime.coprime_iff_not_dvd.mpr (fun dv => (prime.dvd_factorial.mp dv).not_gt pk)
    have hit := progression_hits a K.factorial p R cp
    have cast : (((range R).filter (fun i => p∣a+K.factorial*i)).card:ℝ) ≤
        (R/p:ℕ)+(1:ℝ) := by exact_mod_cast hit
    have rounded : ((R/p:ℕ):ℝ) ≤ (R:ℝ)*(p:ℝ)⁻¹ := by simpa [div_eq_mul_inv] using
      (Nat.cast_div_le (m:=R) (n:=p) : ((R/p:ℕ):ℝ) ≤ (R:ℝ)/p)
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ ((R:ℝ)*(p:ℝ)⁻¹+1)*(p:ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (square_tail K h Kp) (by positivity)) (harmonic_bound K h)

/-- Every sufficiently large hidden square has a row with at least
(1 - α)h distinct prime divisors, uniformly in both endpoints. -/
theorem large_prime_row (α : ℝ) (αp : 0<α) :
    ∀ᶠ h : ℕ in atTop, ∀ a b : ℕ, Block a b h →
      ∃ i : Fin h, (1-α)*(h:ℝ) ≤ (a+i.val).primeFactors.card := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos αp)
  let K := k+1
  let Q := K.factorial
  have Kp : 0<K := by dsimp [K]; omega
  have Qp : 0<Q := Nat.factorial_pos _
  have Qr : (0:ℝ)<Q := by exact_mod_cast Qp
  have small : (K:ℝ)⁻¹ < α/2 := by simpa [K,one_div] using hk
  have log_ratio : Tendsto (fun h : ℕ => (1+Real.log h)/(h:ℝ)) atTop (nhds 0) := by
    have t := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Function.comp_def,add_div] using (tendsto_one_div_atTop_nhds_zero_nat.add t)
  have ep : 0<α/(8*Q) := by positivity
  filter_upwards [eventually_ge_atTop (4*Q),log_ratio.eventually_lt_const ep] with h hh lh
  intro a b block
  let R := h/(2*Q)
  let A := Q*(a/Q+1)+1
  have hp : 0<h := by omega
  have hrp : 0<R := (Nat.div_pos (by omega) (by omega))
  have div_bound : R*(2*Q) ≤ h := Nat.div_mul_le_self _ _
  have rem : h < R*(2*Q)+2*Q := Nat.lt_div_mul_add (by omega)
  have upper : h≤4*Q*R := by nlinarith only [rem,Nat.mul_le_mul_left (2*Q) hrp]
  have hr : (0:ℝ)<h := by exact_mod_cast hp
  have hscaled : (h:ℝ)≤4*(Q:ℝ)*R := by exact_mod_cast upper
  have rate := (div_lt_iff₀ hr).mp lh
  have per : α/(8*(Q:ℝ))*(4*Q*R)=(α/2)*R := by field_simp; ring
  have costBound := progression_cost A K h R Kp
  have total : (∑ i ∈ range R, cost K h (A+Q*i)) ≤ ∑ _i ∈ range R, α := by
    simp only [sum_const,card_range,nsmul_eq_mul]
    have hlin := (mul_le_mul_of_nonneg_left hscaled ep.le).trans_eq per
    have hlin' := mul_le_mul_of_nonneg_left small.le (Nat.cast_nonneg (α:=ℝ) R)
    dsimp only [Q] at *
    linarith
  obtain ⟨i,hi,ci⟩ := Finset.exists_le_of_sum_le (⟨0,mem_range.mpr hrp⟩) total
  have ir := mem_range.mp hi
  let m := A+Q*i
  have qa := Nat.div_mul_le_self a Q
  have ra := Nat.lt_div_mul_add (a:=a) Qp
  have topA : A≤a+Q+1 := by dsimp [A]; nlinarith
  have botA : a≤A := by dsimp [A]; nlinarith
  have ge : a ≤ m := botA.trans (Nat.le_add_right _ _)
  have mp : 0 < m := by dsimp [m,A]; omega
  have top : m < a+h := by
    have step := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt ir)
    dsimp [m]
    nlinarith
  let j : Fin h := ⟨m-a,by omega⟩
  have mj : a+j.val=m := by dsimp [j]; omega
  have avoid (p : ℕ) (pf : p∈m.primeFactors) : K<p := by
    by_contra! le
    have pp := Nat.prime_of_mem_primeFactors pf
    have dQ : p∣Q := Nat.dvd_factorial pp.pos le
    have dv : p∣Q*(a/Q+1)+Q*i := dvd_add (dvd_mul_of_dvd_left dQ _) (dvd_mul_of_dvd_left dQ _)
    have one : p∣1 := (Nat.dvd_add_iff_left dv).mpr
      (by simpa [m,A,add_comm,add_left_comm,add_assoc] using Nat.dvd_of_mem_primeFactors pf)
    exact pp.ne_one (Nat.dvd_one.mp one)
  have cover := row_cover (b:=b) (h:=h) mp (fun col => (by simpa [mj] using block j col))
  rw [cost_row mp avoid] at cover
  refine ⟨j,?_⟩
  rw [mj]
  have useCost := mul_le_mul_of_nonneg_left ci (Nat.cast_nonneg (α:=ℝ) h)
  change (h:ℝ) * cost K h m ≤ _ at useCost
  linarith

end RavskyRows
