import Mathlib

/-! A finite fourth-moment bound for the number of distinct prime factors in a
prescribed finite set. Expanding four centered divisibility indicators transfers
the integer average to independent Bernoulli variables with error at most 16
per ordered tuple. -/
namespace RavskyMoments

open Finset
open scoped BigOperators

noncomputable def weight (p : ℕ) : ℝ := (p:ℝ)⁻¹
noncomputable def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, weight p
def count (s : Finset ℕ) (n : ℕ) := (s.filter (· ∣ n)).card
private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
private noncomputable def centered (p n : ℕ) := hit p n-weight p
private noncomputable def forced (s : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ s, p ∣ n then 1 else 0
private noncomputable def sample (s : Finset ℕ) (l : List ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, forced s n * (l.map (fun p => centered p n)).prod

/-- The model average forces the primes in s to divide the sample and centers
the successive prime indicators in l. -/
private noncomputable def model (s : Finset ℕ) : List ℕ → ℝ
  | [] => ∏ p ∈ s, weight p
  | p::t => model (insert p s) t-weight p*model s t

private theorem sample_step (s : Finset ℕ) (p N : ℕ) (t : List ℕ) :
    sample s (p::t) N = sample (insert p s) t N - weight p*sample s t N := by
  classical
  unfold sample
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have prod : forced s n * hit p n = forced (insert p s) n := by
    by_cases a : ∀ q ∈ s, q ∣ n <;> by_cases b : p ∣ n <;> simp [forced,hit,a,b]
  simp only [List.map_cons,List.prod_cons,centered]
  rw [←prod]
  ring

private theorem product_dvd {s : Finset ℕ} (pp : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (∏ p ∈ s,p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  have cp : Set.Pairwise (s : Set ℕ) (fun p q => Nat.Coprime p q) :=
    fun p hp q hq => (Nat.coprime_primes (pp p hp) (pp q hq)).mpr
  change s.prod id ∣ n ↔ _
  rw [← Finset.lcm_eq_prod (f:=id) cp]
  exact Finset.lcm_dvd_iff

private theorem transfer (l : List ℕ) (s : Finset ℕ) (N : ℕ)
    (ps : ∀ p ∈ s, p.Prime) (pl : ∀ p ∈ l, p.Prime) :
    |sample s l N - N * model s l| ≤ 2^l.length := by
  classical
  induction l generalizing s with
  | nil =>
    let d : ℕ := ∏ p ∈ s,p
    have dp : 0 < d := prod_pos fun p hp => (ps p hp).pos
    have prodw : (∏ p ∈ s, weight p) = ((d:ℕ):ℝ)⁻¹ := by simp [weight,d]
    have evaln (n : ℕ) : forced s n = if d ∣ n then 1 else 0 := by
      unfold forced
      simp only [← product_dvd ps n]
      rfl
    have eval : sample s [] N = ((N/d:ℕ):ℝ) := by
      simp [sample,evaln,←Nat.Ioc_filter_dvd_card_eq_div]
    rw [eval,model,prodw,← div_eq_mul_inv,abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
    have pos : (0:ℝ)<d := by exact_mod_cast dp
    have rem : (N:ℝ) < ((N/d:ℕ):ℝ)*d+d := by exact_mod_cast Nat.lt_div_mul_add (a:=N) dp
    have upper : (N:ℝ)/d < (N/d:ℕ)+1 := (div_lt_iff₀ pos).mpr (by nlinarith)
    simp only [List.length_nil,pow_zero]
    linarith
  | cons p t ih =>
    have prime := pl p (by simp)
    have tail : ∀ q ∈ t, q.Prime := fun q h => pl q (by simp [h])
    have newPrimes : ∀ q ∈ insert p s, q.Prime := by simpa using And.intro prime ps
    have nonneg : 0≤weight p := by simp [weight]
    have small : weight p≤1 := by
      apply inv_le_one_of_one_le₀
      exact_mod_cast prime.one_le
    have A := ih (insert p s) newPrimes tail
    have B := ih s ps tail
    rw [sample_step,model]
    calc
      _ = |(sample (insert p s) t N-N*model (insert p s) t) -
          weight p*(sample s t N-N*model s t)| := by congr 1; ring
      _ ≤ |sample (insert p s) t N-N*model (insert p s) t| +
          weight p*|sample s t N-N*model s t| := by
            simpa [abs_mul,abs_of_nonneg nonneg] using
              abs_sub (sample (insert p s) t N-N*model (insert p s) t)
                (weight p*(sample s t N-N*model s t))
      _ ≤ 2^t.length + 1*2^t.length :=
        add_le_add A (mul_le_mul small B (abs_nonneg _) (by norm_num))
      _ = _ := by simp [pow_succ]; ring

private theorem fourth_bernoulli (x : ℝ) : x-4*x^2+6*x^3-3*x^4 ≤ x := by
  nlinarith only [sq_nonneg x, sq_nonneg (x-x^2)]

private theorem variance_product {x y : ℝ} (xp : 0≤x) (yp : 0≤y) (_xs : x≤1) (ys : y≤1) :
    (x-x^2)*(y-y^2) ≤ x*y := by
  apply mul_le_mul (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg y]) _ xp
  nlinarith [mul_nonneg yp (sub_nonneg.mpr ys)]

private noncomputable def diagonal (p q r s : ℕ) : ℝ :=
  (if q=p then if r=p then if s=p then weight p else 0 else 0 else 0) +
  (if q=p then if s=r then weight p*weight r else 0 else 0) +
  (if r=p then if s=q then weight p*weight q else 0 else 0) +
  (if r=q then if s=p then weight p*weight q else 0 else 0)

private theorem model_le (p q r s : ℕ) (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) : model ∅ [p,q,r,s] ≤ diagonal p q r s := by
  have pos (a : ℕ) : 0≤weight a := by simp [weight]
  have le (a : ℕ) (ha : a.Prime) : weight a≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast ha.one_le)
  have single := fourth_bernoulli (weight p)
  have prodq := variance_product (pos p) (pos q) (le p pp) (le q pq)
  have prodr := variance_product (pos p) (pos r) (le p pp) (le r pr)
  have nonneg := sq_nonneg (weight p)
  by_cases hq : q=p <;> try subst q
  all_goals by_cases hr : r=p <;> try subst r
  all_goals try (by_cases hrq : r=q <;> try subst r)
  all_goals by_cases hs : s=p <;> try subst s
  all_goals try (by_cases hsq : s=q <;> try subst s)
  all_goals try (by_cases hsr : s=r <;> try subst s)
  all_goals try have hq' := Ne.symm hq
  all_goals try have hr' := Ne.symm hr
  all_goals try have hrq' := Ne.symm hrq
  all_goals try have hs' := Ne.symm hs
  all_goals try have hsq' := Ne.symm hsq
  all_goals try have hsr' := Ne.symm hsr
  all_goals simp_all [model,diagonal] <;> nlinarith

private noncomputable def quad (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P, f p q r s

private theorem expand_count (P : Finset ℕ) (n : ℕ) :
    ((count P n:ℝ)-mass P)^4 =
      quad P (fun p q r s => centered p n * (centered q n * (centered r n * centered s n))) := by
  have cent : (count P n:ℝ)-mass P = ∑ p ∈ P, centered p n := by
    simp [count,mass,centered,hit,Finset.sum_sub_distrib]
  rw [cent]
  let A := ∑ p ∈ P, centered p n
  calc
    _ = A*(A*(A*A)) := by change A^4 = _; ring
    _ = _ := by
      simp only [A,quad,Finset.sum_mul,Finset.mul_sum]
      simp only [mul_comm,mul_assoc]

private theorem sum_sample (P : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ((count P n:ℝ)-mass P)^4) =
      quad P (fun p q r s => sample ∅ [p,q,r,s] N) := by
  classical
  simp only [expand_count,quad,sample,forced,Finset.notMem_empty,IsEmpty.forall_iff,
    implies_true,if_true,one_mul,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]

private theorem sum_diagonal (P : Finset ℕ) :
    quad P diagonal = mass P + 3*(mass P)^2 := by
  classical
  have inner (p q r : ℕ) (hp : p∈P) (hq : q∈P) (hr : r∈P) :
      (∑ s ∈ P, diagonal p q r s) =
      (if q=p then if r=p then weight p else 0 else 0) +
      (if q=p then weight p*weight r else 0) +
      (if r=p then weight p*weight q else 0) +
      (if r=q then weight p*weight q else 0) := by
    by_cases eq₁ : q=p <;> by_cases eq₂ : r=p <;> by_cases eq₃ : r=q <;>
      simp [diagonal,eq₁,eq₂,eq₃,hp,hq,hr,Finset.sum_add_distrib]
  have mid (p q : ℕ) (hp : p∈P) (hq : q∈P) :
      (∑ r ∈ P, ∑ s ∈ P, diagonal p q r s) =
      (if q=p then weight p + weight p*mass P else 0) + 2*(weight p*weight q) := by
    rw [sum_congr rfl (inner p q · hp hq ·)]
    by_cases eq : q=p
    all_goals simp [eq,hp,hq,mass,sum_add_distrib,←mul_sum,two_mul]
    all_goals ring
  have outer (p : ℕ) (hp : p∈P) :
      (∑ q ∈ P, ∑ r ∈ P, ∑ s ∈ P, diagonal p q r s) =
      weight p + 3*weight p*mass P := by
    rw [sum_congr rfl (mid p · hp ·)]
    simp [hp,mass,sum_add_distrib,←mul_assoc,←mul_sum]
    ring
  unfold quad
  rw [sum_congr rfl outer,sum_add_distrib]
  simp only [←sum_mul,←mul_sum,mass]
  ring

/-- Finite fourth central moment of the count of distinct prime factors from P.
The sum is unnormalized and runs over the positive integers up to N. -/
theorem fourth_moment (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ((count P n:ℝ)-mass P)^4) ≤
    (N:ℝ)*(mass P+3*(mass P)^2)+16*(P.card:ℝ)^4 := by
  classical
  have term (p q r s : ℕ) (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hs : s ∈ P) :
      sample ∅ [p,q,r,s] N ≤ N*diagonal p q r s+16 := by
    have t := transfer [p,q,r,s] ∅ N (by simp) (by simp [primes p hp,primes q hq,primes r hr,primes s hs])
    have bound := (abs_le.mp t).2
    have d := mul_le_mul_of_nonneg_left (model_le p q r s (primes p hp) (primes q hq)
      (primes r hr) (primes s hs)) (Nat.cast_nonneg (α:=ℝ) N)
    norm_num at bound
    linarith
  rw [sum_sample]
  calc
    _ ≤ quad P (fun p q r s => N*diagonal p q r s+16) := by
      unfold quad
      gcongr with p hp q hq r hr s hs
      exact term p q r s hp hq hr hs
    _ = _ := by
      simp only [quad,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
        ←sum_diagonal P]
      ring

/-- Integers whose truncated count differs from its prime reciprocal mass by at least t. -/
noncomputable def exceptional (P : Finset ℕ) (N : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (fun n => t ≤ |(count P n:ℝ)-mass P|)

theorem exceptional_bound (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ((exceptional P N t).card:ℝ)*t^4 ≤
      (N:ℝ)*(mass P+3*(mass P)^2)+16*(P.card:ℝ)^4 := by
  classical
  calc
    _ = ∑ _n ∈ exceptional P N t, t^4 := by simp
    _ ≤ ∑ n ∈ exceptional P N t, ((count P n:ℝ)-mass P)^4 := by
      apply sum_le_sum
      intro n hn
      have large := (mem_filter.mp hn).2
      calc
        _ ≤ |(count P n:ℝ)-mass P|^4 := pow_le_pow_left₀ ht large 4
        _ = _ := by rw [←abs_pow,abs_of_nonneg (by positivity)]
    _ ≤ ∑ n ∈ Ioc 0 N, ((count P n:ℝ)-mass P)^4 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    _ ≤ _ := fourth_moment P primes N

end RavskyMoments
