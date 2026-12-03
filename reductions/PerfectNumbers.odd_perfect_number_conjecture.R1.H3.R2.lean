import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1
import Mathlib

/-!
# Large prime divisors and the least prime of an odd perfect number

Iannucci proved that the second-largest prime divisor exceeds 10000
(Math. Comp. 68, 1749–1760, https://doi.org/10.1090/S0025-5718-99-01126-6).
The first hypothesis asks for this consequence. Removing two such primes
from the abundancy product raises the minimum support size to 87 when
the least prime is 19, and to 117 when the least prime is at least 23.
At these boundary sizes, inserting a missing small prime in the remainder
shows that every prime in the respective interval must divide the number.

The divisor-sum estimate and exchange argument build on @xor2k's proof
of the 84-prime case, PerfectNumbers.odd_perfect_number_conjecture.R1.H3.R1.H2.R1.H1.
The 23-primorial gives a small decidable sieve for the four rational products.
-/
namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2
open Finset

private theorem ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / (b-1) ≤ (a : ℚ) / (a-1) := by
  have A : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have B : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem ratio_one {p : ℕ} (h : 2 ≤ p) : (1 : ℚ) ≤ (p : ℚ)/(p-1) := by
  have H : (2 : ℚ) ≤ p := by exact_mod_cast h
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem exchange {S T : Finset ℕ} (f : ℕ → ℚ) (cut : ℚ) (c1 : 1 ≤ cut)
    (hc : S.card ≤ T.card) (pos : ∀ p ∈ S, 0 ≤ f p)
    (lower : ∀ p ∈ T, cut ≤ f p) (upper : ∀ p ∈ S, p ∉ T → f p ≤ cut) :
    ∏ p ∈ S, f p ≤ ∏ p ∈ T, f p := by
  have size : (S \ T).card ≤ (T \ S).card := by
    have h := card_sdiff_add_card_inter S T
    have g := card_sdiff_add_card_inter T S
    rw [inter_comm T S] at g
    omega
  have lhs : ∏ p ∈ S \ T, f p ≤ cut^(S \ T).card := by
    rw [← prod_const]
    exact prod_le_prod (fun p hp => pos p (mem_sdiff.mp hp).1)
      (fun p hp => upper p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have rhs : cut^(T \ S).card ≤ ∏ p ∈ T \ S, f p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => by linarith) (fun p hp => lower p (mem_sdiff.mp hp).1)
  conv_lhs => rw [← prod_inter_mul_prod_sdiff S T f]
  conv_rhs => rw [← prod_inter_mul_prod_sdiff T S f, inter_comm T S]
  exact mul_le_mul_of_nonneg_left (lhs.trans ((pow_le_pow_right₀ c1 size).trans rhs))
    (prod_nonneg fun p hp => pos p (mem_inter.mp hp).1)

private theorem interval_product {T : ℕ → Prop} [DecidablePred T] {S : Finset ℕ} {lo hi : ℕ} (hlo : 2 ≤ lo) (hhi : lo ≤ hi)
    (admissible : ∀ p, p.Prime → lo ≤ p → T p) (hs : ∀ p ∈ S, p.Prime ∧ lo ≤ p)
    (hc : S.card ≤ ((Icc lo hi).filter T).card) :
    (∏ p ∈ S, (p : ℚ)/(p-1)) ≤ ∏ p ∈ (Icc lo hi).filter T, (p : ℚ)/(p-1) := by
  apply exchange (fun p => (p : ℚ)/(p-1)) ((hi : ℚ)/(hi-1)) (ratio_one (hlo.trans hhi)) hc
  · exact fun p hp => zero_le_one.trans (ratio_one (hlo.trans (hs p hp).2))
  · intro p hp
    obtain ⟨hp,_⟩ := mem_filter.mp hp
    obtain ⟨u,v⟩ := mem_Icc.mp hp
    exact ratio_anti (hlo.trans u) v
  · intro p hp hnot
    have le : hi ≤ p := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs p hp).2,h.le⟩,admissible p (hs p hp).1 (hs p hp).2⟩)
    exact ratio_anti (hlo.trans hhi) le

private theorem perfect_product {n : ℕ} (perf : Nat.Perfect n) :
    (2 : ℚ) ≤ ∏ p ∈ n.primeFactors, (p : ℚ)/(p-1) := by
  let f := fun p : ℕ => (p : ℚ)/(p-1)
  have hn := perf.2.ne'
  have prod_n : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ)^(n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have ub : ((∑ d ∈ n.divisors, d : ℕ) : ℚ) ≤ (n : ℚ) * ∏ p ∈ n.primeFactors, f p := by
    rw [Nat.sum_divisors hn, prod_n, ← prod_mul_distrib]
    push_cast
    apply prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hpr.two_le
      have hg := geom_sum_mul (p : ℚ) (n.factorization p+1)
      dsimp [f]
      rw [← mul_div_assoc,le_div_iff₀ (by linarith),hg,pow_succ]
      linarith
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at ub
  push_cast at ub
  have npos : (0 : ℚ) < n := by exact_mod_cast perf.2
  change 2 ≤ ∏ p ∈ n.primeFactors, f p
  nlinarith

private theorem remove_two {n p q lo : ℕ} (perf : Nat.Perfect n) (rough : lo ≤ n.minFac)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (pq : p ≠ q)
    (pl : 10000 ≤ p) (ql : 10000 ≤ q) :
    let S := (n.primeFactors.erase p).erase q
    S.card+2=n.primeFactors.card ∧ (∀ r ∈ S, r.Prime ∧ lo ≤ r) ∧
    (2 : ℚ) ≤ (10000/9999 : ℚ)^2 * ∏ r ∈ S, (r : ℚ)/(r-1) := by
  let F := n.primeFactors
  let S := (F.erase p).erase q
  let f := fun r : ℕ => (r : ℚ)/(r-1)
  have qp : q ∈ F.erase p := mem_erase.mpr ⟨Ne.symm pq,hq⟩
  have sub : S ⊆ F := (erase_subset q _).trans (erase_subset p F)
  refine ⟨?_,?_,?_⟩
  · have a := card_erase_add_one hp
    have b := card_erase_add_one qp
    change S.card+2=F.card
    change (F.erase p).card+1=F.card at a
    change S.card+1=(F.erase p).card at b
    omega
  · intro r hr
    have h := sub hr
    have pr := Nat.prime_of_mem_primeFactors h
    exact ⟨pr,rough.trans (Nat.minFac_le_of_dvd pr.two_le (Nat.dvd_of_mem_primeFactors h))⟩
  · have peq := mul_prod_erase F f hp
    have qeq := mul_prod_erase (F.erase p) f qp
    have lower := perfect_product perf
    change (2 : ℚ) ≤ ∏ r ∈ F, f r at lower
    rw [← peq,← qeq,← mul_assoc] at lower
    have pbound : f p ≤ (10000/9999 : ℚ) := (ratio_anti (a:=10000) (by decide) pl).trans (by norm_num)
    have qbound : f q ≤ (10000/9999 : ℚ) := (ratio_anti (a:=10000) (by decide) ql).trans (by norm_num)
    have q0 : 0 ≤ f q := zero_le_one.trans (ratio_one (by omega))
    have prod0 : 0 ≤ ∏ r ∈ S, f r := prod_nonneg fun r hr =>
      zero_le_one.trans (ratio_one (Nat.prime_of_mem_primeFactors (sub hr)).two_le)
    change (2 : ℚ) ≤ (10000/9999 : ℚ)^2 * ∏ r ∈ S, f r
    apply lower.trans
    apply mul_le_mul_of_nonneg_right _ prod0
    rw [sq]
    exact mul_le_mul pbound qbound q0 (by norm_num)

private theorem next_prime {p : ℕ} (prime : p.Prime) (low : 19 ≤ p) (different : p ≠ 19) :
    23 ≤ p := by
  by_contra! h
  have cases : p=20 ∨ p=21 ∨ p=22 := by omega
  rcases cases with h|h|h <;> rw [h] at prime <;> norm_num at prime

private theorem sieve_of_prime {p : ℕ} (hp : p.Prime) (low : 19 ≤ p) :
    p=19 ∨ p=23 ∨ p.Coprime 223092870 := by
  by_cases e : p=19
  · exact Or.inl e
  by_cases g : p=23
  · exact Or.inr (Or.inl g)
  right
  right
  have h := next_prime hp low e
  have primorial_value : primorial 23 = 223092870 := by decide
  rw [← primorial_value,hp.coprime_iff_not_dvd,hp.dvd_primorial_iff]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem support_tables :
    let interval := fun a b : ℕ => (Icc a b).filter (fun p : ℕ => p=19 ∨ p=23 ∨ p.Coprime 223092870)
    let product := fun S : Finset ℕ => ∏ r ∈ S, (r : ℚ)/(r-1)
    let A := (10000/9999 : ℚ)^2
    ((interval 19 467).card=84 ∧ A * product (interval 19 467) < 2) ∧
    ((interval 19 487).card=86 ∧ A * product (interval 19 487) < 2 * ((293:ℚ)/(293-1))) ∧
    ((interval 23 673).card=114 ∧ A * product (interval 23 673) < 2) ∧
    ((interval 23 683).card=116 ∧ A * product (interval 23 683) < 2 * ((457:ℚ)/(457-1))) := by
  decide +kernel

private theorem force_support {T : ℕ → Prop} [DecidablePred T] {S : Finset ℕ} {lo b c t k : ℕ} (hlo : 2 ≤ lo)
    (lb : lo ≤ b) (lc : lo ≤ c)
    (admissible : ∀ p, p.Prime → lo ≤ p → T p) (hS : ∀ p ∈ S, p.Prime ∧ lo ≤ p)
    (lower : (2 : ℚ) ≤ (10000/9999 : ℚ)^2 * ∏ p ∈ S, (p : ℚ)/(p-1))
    (first : ((Icc lo b).filter T).card = k ∧
      (10000/9999 : ℚ)^2 * (∏ r ∈ (Icc lo b).filter T, (r : ℚ)/(r-1)) < 2)
    (second : ((Icc lo c).filter T).card = k+2 ∧
      (10000/9999 : ℚ)^2 * (∏ r ∈ (Icc lo c).filter T, (r : ℚ)/(r-1)) <
        2 * ((t:ℚ)/(t-1))) :
    k < S.card ∧ (S.card = k+1 → ∀ p : ℕ, p.Prime → lo ≤ p → p ≤ t → p ∈ S) := by
  let f := fun r : ℕ => (r : ℚ)/(r-1)
  let A := (10000/9999 : ℚ)^2
  have pos : 0 ≤ A := sq_nonneg _
  constructor
  · by_contra! bad
    have hc : S.card ≤ ((Icc lo b).filter T).card := by rwa [first.1]
    have u := interval_product hlo lb admissible hS hc
    exact (not_lt_of_ge (lower.trans (mul_le_mul_of_nonneg_left u pos))) first.2
  · intro sc p pr pl pt
    by_contra missing
    have hp0 : 0 ≤ f p := zero_le_one.trans (ratio_one (hlo.trans pl))
    have hI : ∀ q ∈ insert p S, q.Prime ∧ lo ≤ q := by
      intro q h
      rcases mem_insert.mp h with rfl|mem
      · exact ⟨pr,pl⟩
      · exact hS q mem
    have hc : (insert p S).card ≤ ((Icc lo c).filter T).card := by
      rw [card_insert_of_notMem missing,sc,second.1]
    have u := interval_product hlo lc admissible hI hc
    rw [prod_insert missing] at u
    have h2 : (2 : ℚ) * ((t:ℚ)/(t-1)) ≤ A * (∏ r ∈ (Icc lo c).filter T, f r) := by
      calc
        _ ≤ 2 * f p := mul_le_mul_of_nonneg_left (ratio_anti (hlo.trans pl) pt) (by norm_num)
        _ ≤ (A * ∏ r ∈ S, f r) * f p := mul_le_mul_of_nonneg_right lower hp0
        _ = A * (f p * ∏ r ∈ S, f r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left u pos
    exact (not_lt_of_ge h2) second.2

/-- A weak form of Iannucci's second-largest-prime theorem. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ 10000 ≤ p ∧ 10000 ≤ q

/-- When the least prime is exactly 19, the first possible support size forces
every prime in the displayed interval. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → n.minFac = 19 → 87 ≤ n.primeFactors.card →
    (n.primeFactors.card = 87 → ∀ p : ℕ, p.Prime → 19 ≤ p → p ≤ 293 → p ∣ n) → False

/-- For a least prime of at least 23 the corresponding support starts at 117. -/
def H3 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 23 ≤ n.minFac → 117 ≤ n.primeFactors.card →
    (n.primeFactors.card = 117 → ∀ p : ℕ, p.Prime → 23 ≤ p → p ≤ 457 → p ∣ n) → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1.H3 := by
  intro large case19 case23 n perf odd
  by_contra! rough
  obtain ⟨p,hp,q,hq,pq,pl,ql⟩ := large n perf odd
  let S := (n.primeFactors.erase p).erase q
  have sub : S ⊆ n.primeFactors := (erase_subset q _).trans (erase_subset p _)
  obtain ⟨cert19,cert293,cert23,cert457⟩ := support_tables
  by_cases eq : n.minFac=19
  · obtain ⟨size,hs,low⟩ := remove_two perf rough hp hq pq pl ql
    have C := force_support (S:=S) (by decide : 2≤19) (by decide : 19≤467)
      (by decide : 19≤487) (fun _ pr h => sieve_of_prime pr h) hs low cert19 cert293
    change S.card+2=n.primeFactors.card at size
    apply case19 n perf odd eq (by omega)
    intro atEdge r hr rlo rhi
    exact Nat.dvd_of_mem_primeFactors (sub (C.2 (by omega) r hr rlo rhi))
  · have nh : n ≠ 1 := by
      intro he
      simp [he] at rough
    have prime := Nat.minFac_prime nh
    have next := next_prime prime rough eq
    obtain ⟨size,hs,low⟩ := remove_two perf next hp hq pq pl ql
    have C := force_support (S:=S) (by decide : 2≤23) (by decide : 23≤673)
      (by decide : 23≤683) (fun _ pr h => sieve_of_prime pr (by omega)) hs low cert23 cert457
    change S.card+2=n.primeFactors.card at size
    apply case23 n perf odd next (by omega)
    intro atEdge r hr rlo rhi
    exact Nat.dvd_of_mem_primeFactors (sub (C.2 (by omega) r hr rlo rhi))

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R2
