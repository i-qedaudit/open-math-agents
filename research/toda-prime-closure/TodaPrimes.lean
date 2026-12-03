import Mathlib

/-!
# Toda primes, finite predecessor closures and bounds for exceptions

This file includes the definition of a Toda prime and the two elementary deductions
from the upstream Toda-prime reduction. Authorship and source links are in README.md.
The final theorems give conclusions for entire intervals and bound the exceptions in
every initial segment of the positive integers.
-/

namespace OMA.S_arxiv_2511_19744
def IsTodaPrime (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ (p - 1) ∣ 4 * n ∧ Nat.Coprime p (4 * n / (p - 1))

end OMA.S_arxiv_2511_19744

namespace OMA.R_arxiv_2511_19744_R2
open OMA.S_arxiv_2511_19744
lemma isTodaPrime_of {n p : ℕ} (hp : p.Prime) (hodd : Odd p) (hd : (p - 1) ∣ 4 * n)
    (hpn : ¬ p ∣ n) : IsTodaPrime n p := by
  have hp2 : p ≠ 2 := fun h => by subst h; exact absurd hodd (by decide)
  have hp4 : ¬ p ∣ 4 := fun h4 => by
    have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  refine ⟨hp, hodd, hd, (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_⟩
  have h4n : p ∣ 4 * n := h.trans (Nat.div_dvd_of_dvd hd)
  rcases (Nat.Prime.dvd_mul hp).1 h4n with h1 | h1
  · exact hp4 h1
  · exact hpn h1

/-- A Toda prime of `n` never divides `n`. -/
lemma not_dvd_of_isTodaPrime {n p : ℕ} (h : IsTodaPrime n p) : ¬ p ∣ n := by
  obtain ⟨hp, -, hd, hc⟩ := h
  intro hpn
  have h4 : p ∣ 4 * n / (p - 1) * (p - 1) := by
    rw [Nat.div_mul_cancel hd]; exact Dvd.dvd.mul_left hpn 4
  have h2 := hp.two_le
  rcases (Nat.Prime.dvd_mul hp).1 h4 with h | h
  · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)
  · have := Nat.le_of_dvd (by omega) h
    omega


end OMA.R_arxiv_2511_19744_R2

namespace OMA.R_arxiv_2511_19744_R2_H2_R1
open OMA.S_arxiv_2511_19744
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 3 ∣ n → ¬ 5 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ 4 * n) →
    (3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) ∣ n →
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p

end OMA.R_arxiv_2511_19744_R2_H2_R1

namespace TodaClosure

open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R2

/-- Every prime divisor has its predecessor dividing the specified multiple. -/
def supported (c a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p-1 ∣ c*a

/-- The squarefree odd integers avoiding five and closed under prime predecessors. -/
def admissible (a : ℕ) : Prop := Squarefree a ∧ Odd a ∧ ¬5 ∣ a ∧ supported 4 a

/-- The least prime of a/gcd(a,b) has its predecessor supported by b. This
works for any multiplier and makes no downward-closure assumption on b. -/
theorem least_new_factor {c a b : ℕ} (square : Squarefree a) (closed : supported c a)
    (missing : ¬a ∣ b) :
    let p := (a / a.gcd b).minFac
    p.Prime ∧ p ∣ a ∧ ¬p ∣ b ∧ p-1 ∣ c*b := by
  let g := a.gcd b
  let u := a/g
  let p := u.minFac
  have bne : b ≠ 0 := fun e => missing (by rw [e]; exact dvd_zero _)
  have gu : u*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have gb : g ∣ b := Nat.gcd_dvd_right a b
  have une : u ≠ 1 := by
    intro h
    have eq : g = a := by simpa only [h,one_mul] using gu
    exact missing (eq ▸ gb)
  have hp : p.Prime := Nat.minFac_prime une
  have pu : p ∣ u := Nat.minFac_dvd u
  have pa : p ∣ a := pu.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  have pb : ¬p ∣ b := by
    intro bad
    have co : u.Coprime b := Nat.coprime_div_gcd_of_squarefree square bne
    have common := Nat.dvd_gcd pu bad
    have one : u.gcd b = 1 := co
    rw [one] at common
    exact hp.not_dvd_one common
  have pp := hp.two_le
  have cop : (p-1).Coprime u := by
    apply Nat.coprime_of_dvd
    intro q hq less qu
    have lo : p ≤ q := Nat.minFac_le_of_dvd hq.two_le qu
    have hi := Nat.le_of_dvd (show 0 < p-1 by omega) less
    omega
  have pred := closed p hp pa
  have eq : c*a = (c*g)*u := by rw [← gu]; ring
  rw [eq] at pred
  exact ⟨hp,pa,pb,(cop.dvd_of_dvd_mul_right pred).trans (Nat.mul_dvd_mul_left c gb)⟩

/-- Any admissible integer failing to divide b supplies an explicit Toda prime for b. -/
theorem witness_from_nondivisor {a b : ℕ} (ha : admissible a) (missing : ¬a ∣ b) :
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime b p := by
  obtain ⟨square,odd,five,closed⟩ := ha
  obtain ⟨prime,pa,pb,pred⟩ := least_new_factor square closed missing
  let p := (a / a.gcd b).minFac
  have two : p ≠ 2 := by intro h; exact odd.not_two_dvd_nat (h ▸ pa)
  have nf : p ≠ 5 := by intro h; exact five (h ▸ pa)
  exact ⟨p,nf,isTodaPrime_of prime (prime.odd_of_ne_two two) pred pb⟩

theorem admissible_one : admissible 1 := by
  refine ⟨squarefree_one,by decide,by decide,?_⟩
  intro p hp h
  exact (hp.not_dvd_one h).elim

theorem extend {n p : ℕ} (h : admissible n) (hp : p.Prime) (odd : Odd p) (five : p ≠ 5)
    (newPrime : ¬p ∣ n) (pred : p-1 ∣ 4*n) : admissible (p*n) := by
  obtain ⟨square,on,fiveN,old⟩ := h
  have natFive : Nat.Prime 5 := by decide
  have n5 : ¬5 ∣ p := fun hd => five ((Nat.prime_dvd_prime_iff_eq natFive hp).mp hd).symm
  have multiple : 4*n ∣ 4*(p*n) := Nat.mul_dvd_mul_left 4 (Dvd.intro_left p rfl)
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr newPrime,hp.prime.squarefree,square⟩,
    odd.mul on, fun hd => (natFive.dvd_mul.mp hd).elim n5 fiveN, ?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hqp | hqn
  · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    exact eq ▸ pred.trans multiple
  · exact (old q hq hqn).trans multiple

def extendProduct (n : ℕ) (primes : List ℕ) : ℕ := primes.foldl (fun a p => p*a) n

def certify : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p::ps => decide (p.Prime ∧ Odd p ∧ p ≠ 5 ∧ ¬p ∣ n ∧ p-1 ∣ 4*n) && certify (p*n) ps

theorem certified_admissible (ps : List ℕ) (n : ℕ) (hn : admissible n)
    (verified : certify n ps = true) : admissible (extendProduct n ps) := by
  induction ps generalizing n with
  | nil => exact hn
  | cons p rest ih =>
    obtain ⟨⟨hp,odd,nf,nd,pred⟩,tail⟩ :
        (p.Prime ∧ Odd p ∧ p ≠ 5 ∧ ¬p ∣ n ∧ p-1 ∣ 4*n) ∧ certify (p*n) rest = true := by
      simpa only [certify, Bool.and_eq_true, decide_eq_true_eq] using verified
    exact ih (p*n) (extend hn hp odd nf nd pred) tail

def seed : ℕ := 3 * 7 * 13 * 29 * 43 * 53 * 79 * 157 * 547 * 1093

theorem seed_admissible : admissible seed := by
  let ps : List ℕ := [3,7,13,29,43,53,79,157,547,1093]
  have ok : certify 1 ps = true := by decide +kernel
  have eq : extendProduct 1 ps = seed := by decide +kernel
  exact eq ▸ certified_admissible ps 1 admissible_one ok

abbrev target := OMA.R_arxiv_2511_19744_R2_H2_R1.H2

theorem seeded_witness (answer : target) {n : ℕ} (hn : admissible n) (hs : seed ∣ n) :
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p := by
  have three : 3 ∣ seed := by decide
  exact answer n hn.1 hn.2.1 (three.trans hs) hn.2.2.1 hn.2.2.2 hs

/-- No reference to Toda primes occurs on the right side. -/
theorem target_iff_unbounded : target ↔ ∀ B : ℕ, ∃ a : ℕ, B < a ∧ admissible a := by
  constructor
  · intro answer
    have h : ∀ B : ℕ, ∃ n : ℕ, B < n ∧ admissible n ∧ seed ∣ n := by
      intro B
      induction B with
      | zero => exact ⟨seed,by decide,seed_admissible,dvd_rfl⟩
      | succ b ih =>
        obtain ⟨n,large,hn,seedDvd⟩ := ih
        obtain ⟨p,five,hp⟩ := seeded_witness answer hn seedDvd
        have growth : n < p*n := by
          simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.1.one_lt (show 0<n by omega)
        refine ⟨p*n,by omega,extend hn hp.1 hp.2.1 five (not_dvd_of_isTodaPrime hp) hp.2.2.1,
          seedDvd.trans (Dvd.intro_left p rfl)⟩
    intro B
    obtain ⟨n,hn,good,_⟩ := h B
    exact ⟨n,hn,good⟩
  · intro unbounded n hsq _ _ _ _ _
    obtain ⟨a,large,good⟩ := unbounded n
    apply witness_from_nondivisor good
    intro div
    have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) div
    omega

/-- Failure yields a unique admissible common multiple of every admissible integer. -/
theorem failure_iff_greatest : ¬target ↔
    ∃ b : ℕ, admissible b ∧ ∀ a : ℕ, admissible a → a ∣ b := by
  constructor
  · intro no
    unfold target OMA.R_arxiv_2511_19744_R2_H2_R1.H2 at no
    push Not at no
    obtain ⟨b,square,odd,_,five,closed,_,none⟩ := no
    refine ⟨b,⟨square,odd,five,closed⟩,?_⟩
    intro a ha
    by_contra missed
    obtain ⟨p,diff,toda⟩ := witness_from_nondivisor ha missed
    exact none p diff toda
  · rintro ⟨b,good,greatest⟩ answer
    obtain ⟨a,larger,ha⟩ := target_iff_unbounded.mp answer b
    have small := Nat.le_of_dvd (Nat.pos_of_ne_zero good.1.ne_zero) (greatest a ha)
    omega

theorem greatest_unique {a b : ℕ} (ha : admissible a) (hb : admissible b)
    (ga : ∀ n, admissible n → n ∣ a) (gb : ∀ n, admissible n → n ∣ b) : a = b :=
  Nat.dvd_antisymm (gb a ha) (ga b hb)

end TodaClosure

namespace TodaClosure

/-- A class closed under adjoining each odd prime other than five whose predecessor
divides four times a product of distinct primes already in the class. -/
def successorClosed (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 → ∀ F : Finset ℕ,
    (∀ q ∈ F, q ∈ S) → p-1 ∣ 4*(∏ q ∈ F, q) → p ∈ S

/-- The least such class. The empty product generates 3. -/
def generated (p : ℕ) : Prop := ∀ S : Set ℕ, successorClosed S → p ∈ S

theorem generated_closed : successorClosed {p | generated p} := by
  intro p prime odd five F prior div S close
  exact close p prime odd five F (fun q hq => prior q hq S close) div

/-- A common admissible multiple, obtained without repeating the common prime factors. -/
theorem common_multiple {a b : ℕ} (ha : admissible a) (hb : admissible b) :
    ∃ m : ℕ, admissible m ∧ a ∣ m ∧ b ∣ m := by
  let g := b.gcd a
  let u := b/g
  have eq : u*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
  have ub : u ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b a)
  have da : a ∣ u*a := Dvd.intro_left u rfl
  have db : b ∣ u*a := by
    calc b = u*g := eq.symm
         _ ∣ u*a := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have co : u.Coprime a := Nat.coprime_div_gcd_of_squarefree hb.1 ha.1.ne_zero
  have oddU : Odd u := (Nat.odd_mul.mp (eq.symm ▸ hb.2.1)).1
  refine ⟨u*a,⟨(Nat.squarefree_mul co).mpr ⟨hb.1.squarefree_of_dvd ub,ha.1⟩,oddU.mul ha.2.1,
    ?_,?_⟩,da,db⟩
  · intro h
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with hu | h'
    · exact hb.2.2.1 (hu.trans ub)
    · exact ha.2.2.1 h'
  · intro q hq div
    rcases hq.dvd_mul.mp div with hu | hx
    · exact (hb.2.2.2 q hq (hu.trans ub)).trans (Nat.mul_dvd_mul_left 4 db)
    · exact (ha.2.2.2 q hq hx).trans (Nat.mul_dvd_mul_left 4 da)

private theorem common_finset (F : Finset ℕ)
    (w : ∀ q ∈ F, ∃ a : ℕ, admissible a ∧ q ∣ a) :
    ∃ a : ℕ, admissible a ∧ ∀ q ∈ F, q ∣ a := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1,admissible_one,by simp⟩
  | @insert q F outside ih =>
    obtain ⟨a,ha,qa⟩ := w q (Finset.mem_insert_self _ _)
    obtain ⟨b,hb,all⟩ := ih (fun r hr => w r (Finset.mem_insert_of_mem hr))
    obtain ⟨m,hm,am,bm⟩ := common_multiple ha hb
    refine ⟨m,hm,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with same | rest
    · exact same ▸ qa.trans am
    · exact (all r rest).trans bm

theorem generated_has_witness {p : ℕ} (hp : generated p) :
    p.Prime ∧ ∃ a : ℕ, admissible a ∧ p ∣ a := by
  apply hp {q | q.Prime ∧ ∃ a : ℕ, admissible a ∧ q ∣ a}
  intro q prime odd five F earlier pred
  obtain ⟨a,ha,all⟩ := common_finset F (fun r hr => (earlier r hr).2)
  have prod : (∏ r ∈ F,r) ∣ a :=
    Finset.prod_primes_dvd a (fun r hr => (earlier r hr).1.prime) all
  have prior := pred.trans (Nat.mul_dvd_mul_left 4 prod)
  refine ⟨prime,?_⟩
  by_cases present : q ∣ a
  · exact ⟨a,ha,present⟩
  · exact ⟨q*a,extend ha prime odd five present prior, dvd_mul_right q a⟩

/-- Only primes smaller than p are needed to certify its predecessor. -/
theorem predecessor_prefix {a p : ℕ} (ha : admissible a) (hp : p.Prime) (pa : p ∣ a) :
    p-1 ∣ 4*(∏ q ∈ a.primeFactors with q < p, q) := by
  let lo := a.primeFactors.filter (fun q => q<p)
  let hi := a.primeFactors.filter (fun q => ¬q<p)
  have parts : (∏ q ∈ lo,q)*(∏ q ∈ hi,q)=a :=
    (Finset.prod_filter_mul_prod_filter_not a.primeFactors (fun q => q<p) id).trans
      (Nat.prod_primeFactors_of_squarefree ha.1)
  have co : (p-1).Coprime (∏ q ∈ hi,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨prime,above⟩ := Finset.mem_filter.mp hq
    have qPrime := Nat.prime_of_mem_primeFactors prime
    apply (qPrime.coprime_iff_not_dvd.mpr _).symm
    intro d
    have pp := hp.two_le
    have small := Nat.le_of_dvd (show 0<p-1 by omega) d
    omega
  apply co.dvd_of_dvd_mul_right
  change p-1 ∣ (4*(∏ q ∈ lo,q))*(∏ q ∈ hi,q)
  rw [Nat.mul_assoc,parts]
  exact ha.2.2.2 p hp pa

theorem generated_of_dvd {a : ℕ} (ha : admissible a) (p : ℕ) (hp : p.Prime) (pa : p ∣ a) :
    generated p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have odd := hp.odd_of_ne_two (fun e => ha.2.1.not_two_dvd_nat (e ▸ pa))
    have five : p ≠ 5 := fun e => ha.2.2.1 (e ▸ pa)
    apply generated_closed p hp odd five (a.primeFactors.filter (fun q => q<p)) _
      (predecessor_prefix ha hp pa)
    intro q hq
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hq
    exact ih q lt (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem)

theorem generated_iff {p : ℕ} :
    generated p ↔ p.Prime ∧ ∃ a : ℕ, admissible a ∧ p ∣ a := by
  refine ⟨generated_has_witness, ?_⟩
  rintro ⟨prime,a,ha,div⟩
  exact generated_of_dvd ha p prime div

theorem unbounded_primes_iff : target ↔ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ generated p := by
  rw [target_iff_unbounded]
  constructor
  · intro unbounded B
    by_contra! bounded
    obtain ⟨a,large,ha⟩ := unbounded B.factorial
    have dvd : a ∣ B.factorial := by
      rw [← Nat.prod_primeFactors_of_squarefree ha.1]
      apply Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
      intro q hq
      have prime := Nat.prime_of_mem_primeFactors hq
      have inSet := generated_of_dvd ha q prime (Nat.dvd_of_mem_primeFactors hq)
      have within : q ≤ B := by by_contra! outside; exact bounded q outside inSet
      exact Nat.dvd_factorial prime.pos within
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos _) dvd)) large
  · intro abundant B
    obtain ⟨p,lp,gen⟩ := abundant B
    obtain ⟨_,a,ha,pa⟩ := generated_has_witness gen
    exact ⟨a, lp.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero ha.1.ne_zero) pa), ha⟩

end TodaClosure

namespace TodaClosure
open OMA.S_arxiv_2511_19744

/-- Ford's first prime class in the Carmichael argument, defined by its seeds and
closure under primes with squarefree predecessor and previously present prime factors. -/
def fordPrime (p : ℕ) : Prop :=
  ∀ S : Set ℕ, 2 ∈ S → 3 ∈ S → 7 ∈ S → 13 ∈ S → 43 ∈ S →
    (∀ q : ℕ, q.Prime → Squarefree (q-1) → (∀ r ∈ (q-1).primeFactors, r ∈ S) → q ∈ S) → p ∈ S

theorem ford_inclusion {p : ℕ} (h : fordPrime p) : p = 2 ∨ generated p := by
  have fromSeed (q : ℕ) (prime : q.Prime) (div : q ∣ seed) : generated q :=
    generated_of_dvd seed_admissible q prime div
  apply h {q | q = 2 ∨ generated q} (Or.inl rfl)
    (Or.inr (fromSeed 3 (by decide) (by decide)))
    (Or.inr (fromSeed 7 (by decide) (by decide)))
    (Or.inr (fromSeed 13 (by decide) (by decide)))
    (Or.inr (fromSeed 43 (by decide) (by decide)))
  intro q prime square earlier
  by_cases two : q = 2
  · exact Or.inl two
  apply Or.inr
  have odd := prime.odd_of_ne_two two
  have five : q ≠ 5 := by
    rintro rfl
    exact (show ¬Squarefree (5-1 : ℕ) by decide) square
  have qpos := prime.two_le
  have even : 2 ∣ q-1 := by
    have hmod := Nat.odd_iff.mp odd
    omega
  have m : 2 ∈ (q-1).primeFactors := Nat.prime_two.mem_primeFactors even (by omega)
  let F := (q-1).primeFactors.erase 2
  have decomp : 2*(∏ r ∈ F,r) = q-1 :=
    (Finset.mul_prod_erase (q-1).primeFactors id m).trans (Nat.prod_primeFactors_of_squarefree square)
  apply generated_closed q prime odd five F
  · intro r hr
    obtain ⟨different,mem⟩ := Finset.mem_erase.mp hr
    exact (earlier r mem).resolve_left different
  · exact ⟨2, by change 4 * (∏ r ∈ F,r) = (q-1)*2; rw [← decomp]; ring⟩

theorem ford_unbounded_suffices (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ fordPrime p) : target := by
  apply unbounded_primes_iff.mpr
  intro B
  obtain ⟨p,large,ford⟩ := h (max B 2)
  exact ⟨p,(le_max_left B 2).trans_lt large,
    (ford_inclusion ford).resolve_left (ne_of_gt ((le_max_right B 2).trans_lt large))⟩

theorem all_positive_iff : target ↔ ∀ n : ℕ, 0 < n → ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p := by
  constructor
  · intro yes n pos
    obtain ⟨a,large,good⟩ := target_iff_unbounded.mp yes n
    exact witness_from_nondivisor good (fun d => (not_lt_of_ge (Nat.le_of_dvd pos d)) large)
  · intro all n sq _ _ _ _ _
    exact all n (Nat.pos_of_ne_zero sq.ne_zero)

end TodaClosure

namespace TodaClosure.Fast

def sieveBound : ℕ := 3163

end TodaClosure.Fast

namespace TodaClosure.Certificate

open TodaClosure TodaClosure.Fast OMA.S_arxiv_2511_19744

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

def sieve : ℕ := 0x144829f7919fe31e8baae5338d20b23aab26878ca3a140b6126d57adf562c4209a9dc8813e8f6f445df2e8a891f7790568b63d7cb7c4ebe4e0ce121a7f8c0750856a0aa620d44af35fa27aed74d4b5710c224194dcc6411b50a2157281e975a304ab13b9dc25ecb97f60592f09122b468240e048507e052659317564bdf4ebd161f0801f2c3af042c5c32d0ec8c6f65d451d27d4fa5cb643e245ead30a09090329350af449b016d452bfcedb964f06fc9c798a458ea9f3d54d12d01550e9470085ac47bff8dc685adf153526ebf03e386605aed9d6b1db1b045a3bd858d398c52c6ed0c3fcee259b297e295404ea8052b312bf264408e46ef8d195b558377fefabbb42833ad5058866a90cb5febf72c568536a0cc5e5debf82b6b3a10c34525afbcb7d86a47bb2f91bfc56af263dd4bd388b0ac5bb1798e6633d15f73ce06230f4b3f2f6fd86893029beb750a7c97b5a751716e0eb3fb3f512d49be9fe63cdb73bd39a081ea239b0d58111f56f2752f057bea13679a5c1dc175f54a938fd1929e65009a33663949ab76effaeb838e4cbca5373a00a1a83d8a20cd3165b844c0c5b2e1ccf3442952c0e39f54e85114946d7e63f5dd63b9c38c9d4accb577d51101da48ee4db22ed2703cd008cc0ae73e388445b883cd084c04309570747d3da290c9382c8d0dd0c57755062dfd7030e7f0c82a58c3bae26ecb22bfc1041583ce4d56e928aadd441798acda4b8e79be75e15f7988af7f1d6a911a8f5ede8c79f50ca994f77cab152470be4e19a7bb470a5381a1477b0770dcf4c347eb02cdd49737e1dfb02b07861c73670a74fc7d1d50e15ec60cb2fef81472210754468dbad818c5b2eaedecca11ce4cf8c90bc80724f18f995019eee0da2d6b653a80449ce4e692a3408f9c9f8ef8b36633e6c1a8068d302606054e7e7c4c8c1ebbfcbf65fe6651036061b79f16ef3f94aa643e93b3440b6ce571f60e635cc30efbfed1a86fe66a13671e0befbe4c63948fb17b2f26cd8d344bd0fc3b5dd59c9d7c44fc61ca6a57ef4ed427ee8144314b9883d2ac0482bb6f1d3af8e82e3263ec613acf7197b560837169a08c97271a176e6f31f6599adb36dc092cabac011582342a9acf24600fbcbb843eff4a8b66be51604e0185001b4114383846122624c76d9efe7d18dcfa7f3efb0195c81ae562c7751f51f73293191234dbb14d2b9e481a677570e1adb80ca57cd3edb6e122e15515ac320e50cddf82fc6e1ebe051d760e3fd3b5c68be671bfeb133d25a6939435eee47a46f8a8e481d6644fcfdf5a30483939e3c4d203434320c1e2b7b033bb48e8ea63cb2bef2338deb4a3310b04a5f005f81ffea49c9856f3b5b4b48121d3121ca3399328944512672db74e9e4b7088c1a3a32398b88c8d5cbf80fbdf2058bfe79ebf8c121f1c387bdf770bcedf10dc87ac482cfed04dd5190bc17d979697938fcb5027e0aee467c052d605e47959d1d53321f37e1046c41070830a0fc9d35499c5b9f75daa41a3f1e5040081a2003ec50d7322aab371502cac18fe3d73c28d37da7bdce2128604952ec7fc2966da4a5edf63ed36eec9a3a134bc883c05bf685903546a4190e9373cbf9806cbbe40bae269ec5594b5e55028d1f0eab0267a7ab25bd23dae5663aba9e540b44ddf4529f88bdd0517270c14e3cf0044ebb601afb2d21152a2beb01d0aad3a9d10e9394f54d2d7c75d8d773dd6cf4b5e3aa37a624757aa3c317131c46db7d0ada62541ff6cef329149567f98d81c9f56069ed269a49008be2851d1c3df76d2436f94f4e8f59e978831aad9c672ad80b6f2424ebc21aad8cfeb64625baa6f3d9a41179a4a2f2600373797975a493cdf4fc8fc48a0901139f109f3d732b45df29e3dac932f69f3d32ca644cc9792bed2b73d389526f9637a6ba02d56f55888c5bfb7bf8c289efa52047d53cd8ea8930ae6364e1aae16c7168c432a7452caf7f6537450099cd59a297522aae41f89ab0b6c265b5615b4edb06e269de3f27f6300087dcdd35d38e6352454db85dd663d383e387987b2ffa457fcd9b41a66fdc5c4208c135d819020708a26d21b7a8b282cb7fcb15cc33e9ef411c70658402ffcbb47fee683d607f7b4df5759da746c7b3d05b8bfe84fbcab3d0990199b369c30949dea2add04342ee6905a2c011edf421f347d80d1bdbe999d0d4b3b3c08ce970195da554947bae99ad7a31a7c9b29f8dfac5b227ae508606f548bd21d7104c084bc76b799a505d3208fab2f2439024de41f683d78328a3916c3e07f8c2b669cb3bcf77b2b9853b716f2b9536fd33320d8398da8bb3c8001463c45610350d7d28cb1e90b5294d22743f35cee31638de73d7776140bb076b882e57c618f1f2835540eb81be9f8ec3c8cc02bdae1ae40facac9ac5aa97914ee1c399b8add70a6a331aa52aae920d9ac3b734b49fddf69a041b0a7e7f4c8a2937030ab9f1e7f19f435034da2b99be50fbb05c3df7c325aab3fae52b1e8b42cd01412cefe2e07451440aa9f0a756265153e4bbb56b2d4d66f469be3206c1c8e2b0c4597d0b0fe3ee035e8b2edec58854a3b0c8b56293ef09df45ab1bdcfcfa292a3a6046be792c5409d2a9f65cd824ef5b2248df0f1d45cbe89053d9c61d57c0693849af7d1d495587d892129d5f6849c46b5cdc02467ca06ff775adee829834cf26df37260e6c5483582b844efa6ee169a212ab3163cb1d6b9b1015676ec3c45976720c8b6133b08ad1f7d821b396d3205037f86bfd900a822897d48049258fc678342b5009c686667dc1d459d7bc9c3b0a2750e28f1dd0a4974f164892f1af4161d10d3ebebcbe2dfc0014951df7510ff294325a529c15044f5de0d65eceabf8ee55caf67fa09daf6a87d223990b90b89041a390f9f0d620ff2bb189354fe536add8f0e438e00e420927267a2ee4f8603e410ee10fda2b7e6e2261b4ca9001bf5617e24a2606a1dde077d33ae8642df3463af8f2a9c2ddbe6dfcf6616a6ba51c52809ea528cd7c5f0220ce8e0448031c749a591ecb6936351957440a6dae925ef79e69183ca3657cc41b20b1455a60d9b7314a705d0a3b717e69fa33534e951820bacde16c397c60a4d6538cbf4929c353ed0fd3c986f536a7cadd80db79c85bf0be16f79fb9fe7ed01155d2fde220b9c6d23fa89dab4a6c6793c50d735c8fc153663a39283acb7049663fa833e3348ef1433239ae9869716da23150f0cb6b690a1e4557d6d8f14443d8d18e17bcf1c988445cfd76c51c2a527413e6ad5b1530416885d1c3c75435958521a4f2167621442cd2657ced7433efab98d7a76a0a640daa4e6c3bccea015d23419554f7a2fb142f32f6e766ae95f0c57a17d8aef1dd64d981cbc379b8e47553c37d0c6439c9b8358c8001a75d5e0dc6d3dc93c4cab6fcddb3f0d3819ac1b78473df92fd8cba1307b8af051ca62edef8077bc594d2faf26b0e3838212166e3fec084c2750af8e9d5e72da53e0ab26e8c546cbade8f270e5cb55054d0e9e32e8df4d843cd46fe20bedc31db7aee5ca4f299ffef7f919ecc5bbb1692824b2ec9d84c649191ecd56487052ec6a6ef989b610ff157beaaeeb3f79fc1b466f63326021ee29e1814bbff68df449ec05f25c1893fb6d58f88e8d74aa82e719e697f3353be2a3ec0aba43f1ecaf6a5b83a75c335b67d9b8429e07261a50639ec2e82f0e184502257e0e873e00cf2cf8ea5aadb422a0a166c29b9ab3c64e80a2a811382e9a709532bd0c2e353516b9b7be9211f893941669f6e30ab09aa160f6f1a7f11fd5ef67d028afbd6806a5e6d15b811c839f301f74d3ab614f606788ddf04824d213897d0237b2c70e2ef09017fa5dc7291e5e93562a67ae5844e181ce111332df1816da7d0dd25ff1237dd59f919e7804ca359857c7ceb31a3f0becbb457a81795228b29a8bda687d9641e99aae6640be490bcbbb1d8f8c749f03e0ddc381faf25c0fea7f701ce2f3706fe028f2364e82bd1521826872ac1509020ff97dd02cae5ab2c06c95dfd10d68d369fa9dc78aac1d44e26bd5a1ce00b16bfb4e4500300acf48ff88eb9577e4a37ff5120bd80c7c220cfe0a00e6e460a7a4a1790608cbb494e26b0bd3b9565be96cbf922842417397bcefceb58b6eeee69ba6f5ca2c91126dbc648fcb56d393aec60d466f5a193cb1877904a9c7d2f5924ffe634ac1427d12540d887afaf5364c3d425d2cfde05cba986d612bfaf335ab3c832dd62391d4de83c0c208239cfec5335242c9aede87dc671ac12b4b41974cd8e8f058d9dee295242d6c1e32b5fde0eae5eb1fe9ec068ada79e3f3e8a1d446a6c68605c340644941bc343a808ef0d47b5bb00c64681fcade2befff97aea95439eb7620ff41b9f6c518088ab919b719fc76032418137a0e680167dce444456644ff92ed709a297b583e3d95ab306e1fc9c2f526b9339b6d6e9e77338ce9cd9de04220500953e91752bce5451321e77adb92c4cfd3533ec24b9a6946cac2ceba4f147abfd856aa35deeeef524aa1151560de936435cf453a0637a4b8c4616b9f6ac3e0b263ea46bb141702f9433fa7a7120af8f57052d51ca2f595d67e3608c131912cdfeae949139efb3e2899fc865131bce6fd41553f9bc57fb9d362ea511154b209f882ccbd20c447d817ba05df3b1a70bc372c969fc5b2d089038d959fcffd74aab3dc5acb47dedfe6ce9a8436d773c961621b6fdfe2b46fefa25cf77a38ea4e903b43024f923c13726128d7af19b2022b9e3f52134c17ce91f3e750da180b8be7e1b439099338d844669d906a372900002a0f09d4e80c89ffe318e0b174e677567b393e6c52ff18a3e363fed620d95c21337dfca15f3c0e2ec97d220d737d4cf4f0916d3816d2deb72f2de5e45ad9636fd2fc83648dfbe2683b2da9d2740b38832a918335bb7754d18265c3ee76560a2a454f217e240bcdf132e9117fc13c0423fe20a426bd7fe1c120d9612bea75de0bdf80b8582ba6c5f39feb4a383bb07b4cdc526f3dec33383e3dfc6e3a19c803b6883bfb5ad351c018a81cdd368d72a591acfbdc445228ed754799e3e045f81f9680fea42f28694bf297aa5b333e9040be4730e2649ff5d2c6a3106a8dee286d68359c755092166e3e09d197b5fae1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem sieve_sound : sieve = sieveBound.factorial := by decide +kernel

end TodaClosure.Certificate

namespace TodaClosure.Modular

open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R2 TodaClosure.Fast

/-- A modular inverse certifies that no divisor up to the square root divides p. -/
theorem prime_of_inverse {p s k w : ℕ} (hp : 1 < p) (range : p < (k+1)^2)
    (hs : s = k.factorial) (inv : ((s % p)*w) % p = 1) : p.Prime := by
  by_contra comp
  have prime := Nat.minFac_prime (n := p) (by omega)
  have qp := Nat.minFac_dvd p
  have sq := Nat.minFac_sq_le_self (show 0 < p by omega) comp
  have small : p.minFac ≤ k := by
    by_contra! no
    have ample : (k+1)^2 ≤ p.minFac^2 := Nat.pow_le_pow_left (by omega) 2
    exact (not_lt_of_ge (ample.trans sq)) range
  have qs : p.minFac ∣ s := hs ▸ Nat.dvd_factorial prime.pos small
  have qr := (Nat.dvd_mod_iff qp).mpr qs
  have qw : p.minFac ∣ ((s % p)*w) % p :=
    (Nat.dvd_mod_iff qp).mpr (dvd_mul_of_dvd_left qr w)
  rw [inv] at qw
  exact prime.not_dvd_one qw

def smallSieve : ℕ := 0x192693359a4002b5a4c739d65da6cfd2ba50de4387eed9c5fe0000000000000

theorem smallSieve_correct : smallSieve = (56 : ℕ).factorial := by decide +kernel

def primeTest (s p w : ℕ) : Bool :=
  if p ≤ 56 then decide p.Prime
  else if p ≤ 3163 then decide (((smallSieve % p)*w) % p = 1)
  else decide (p ≤ 10000000 ∧ ((s % p)*w) % p = 1)

theorem primeTest_sound {s p w : ℕ} (hs : s = sieveBound.factorial)
    (test : primeTest s p w = true) : p.Prime := by
  unfold primeTest at test
  split at test
  · exact of_decide_eq_true test
  · rename_i big
    split at test
    · rename_i cap
      exact prime_of_inverse (by omega) (show p < (56+1)^2 by omega)
        smallSieve_correct (of_decide_eq_true test)
    · obtain ⟨cap,inv⟩ : p ≤ 10000000 ∧ ((s % p)*w) % p = 1 := of_decide_eq_true test
      exact prime_of_inverse (by omega) (show p < (3163+1)^2 by omega) hs inv

def regular (a : ℕ) : Prop := Squarefree a ∧ Odd a ∧ supported 4 a

theorem regular_one : regular 1 :=
  ⟨admissible_one.1,admissible_one.2.1,admissible_one.2.2.2⟩

theorem regular_extend {n p : ℕ} (h : regular n) (hp : p.Prime) (odd : Odd p)
    (newPrime : ¬p ∣ n) (pred : p-1 ∣ 4*n) : regular (p*n) := by
  obtain ⟨square,on,old⟩ := h
  have mult : 4*n ∣ 4*(p*n) := Nat.mul_dvd_mul_left 4 (Dvd.intro_left p rfl)
  refine ⟨Nat.squarefree_mul_iff.mpr
    ⟨hp.coprime_iff_not_dvd.mpr newPrime,hp.prime.squarefree,square⟩,odd.mul on,?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hqp | hqn
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ pred.trans mult
  · exact (old q hq hqn).trans mult

def product (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => n
  | (p,_)::rest => product (p*n) rest

def testSteps (s : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (p,w)::rest => (primeTest s p w && decide
      (p % 2 = 1 ∧ n % p ≠ 0 ∧ (4*n) % (p-1) = 0)) && testSteps s (p*n) rest

theorem verified {s : ℕ} (hs : s = sieveBound.factorial) (ps : List (ℕ × ℕ))
    (n : ℕ) (hn : regular n) (ht : testSteps s n ps = true) : regular (product n ps) := by
  induction ps generalizing n with
  | nil => exact hn
  | cons pw rest ih =>
    obtain ⟨p,w⟩ := pw
    obtain ⟨⟨pp,odd,nd,pred⟩,tail⟩ :
        (primeTest s p w = true ∧ p % 2 = 1 ∧ n % p ≠ 0 ∧ (4*n) % (p-1) = 0) ∧
            testSteps s (p*n) rest = true := by
      simpa only [testSteps, Bool.and_eq_true, decide_eq_true_eq] using ht
    exact ih (p*n) (regular_extend hn (primeTest_sound hs pp) (Nat.odd_iff.mpr odd)
      (fun h => nd (Nat.dvd_iff_mod_eq_zero.mp h)) (Nat.dvd_iff_mod_eq_zero.mpr pred)) tail

theorem as_admissible {n : ℕ} (hn : regular n) (five : ¬5 ∣ n) : admissible n :=
  ⟨hn.1,hn.2.1,five,hn.2.2⟩

theorem witness_in {a n : ℕ} (ha : regular a) (missing : ¬a ∣ n) :
    ∃ p : ℕ, p ∣ a ∧ IsTodaPrime n p := by
  obtain ⟨pp,pa,pn,pred⟩ := least_new_factor ha.1 ha.2.2 missing
  have odd := pp.odd_of_ne_two (fun h => ha.2.1.not_two_dvd_nat (h ▸ pa))
  exact ⟨_,pa,isTodaPrime_of pp odd pred pn⟩

theorem two_of_coprime {a b n : ℕ} (ha : regular a) (hb : regular b) (co : a.Coprime b)
    (missingA : ¬a ∣ n) (missingB : ¬b ∣ n) :
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  obtain ⟨p,pa,hp⟩ := witness_in ha missingA
  obtain ⟨q,qb,hq⟩ := witness_in hb missingB
  refine ⟨p,q,?_,hp,hq⟩
  rintro rfl
  exact hp.1.not_dvd_one (show p ∣ 1 from co ▸ Nat.dvd_gcd pa qb)

end TodaClosure.Modular

namespace TodaClosure.Quantitative
open TodaClosure.Modular TodaClosure.Certificate OMA.S_arxiv_2511_19744

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

private def blockA0 : List (ℕ × ℕ) := [
  (3,0), (7,0), (13,0), (29,0), (43,0), (53,0),
  (59,57), (79,55), (107,79), (157,107), (173,24), (317,283),
  (347,104), (349,14), (547,195), (643,226), (709,181), (743,141),
  (827,235), (1039,439), (1093,414), (1487,1393), (1499,1012), (2083,1898),
  (2213,1626), (2237,473), (2423,2418), (2437,176), (2837,623), (2999,2676),
  (3319,2135), (3613,1505), (4157,2544), (4373,3624), (4397,283), (4583,4496),
  (4603,1227), (4957,1204), (5279,333), (6163,1273)]
private def A0 : ℕ := 0xa39d66293240da3d7595218737c5fcd8a9935440c996b2a8cf0e6f8da08023856ed536ea1aa7d750b18e3d3471a69
private theorem goodA0 : regular A0 := by
  have value : product 1 blockA0 = A0 := by decide +kernel
  exact value ▸ verified sieve_sound blockA0 1 regular_one (by decide +kernel)

private def blockA1 : List (ℕ × ℕ) := [
  (6637,4135), (6709,4991), (7717,7679), (8243,4546), (8269,3793), (8747,7096),
  (8923,6554), (9203,4205), (9323,4192), (9749,22), (10267,398), (10559,9902),
  (10739,10639), (11579,8991), (12413,10342), (14533,5080), (14879,5410), (16487,5733),
  (16693,13355), (17989,9549), (18149,587), (18413,5064), (19319,3935), (19853,17381),
  (20533,18498), (21503,13164), (23159,19307), (24943,1137), (25253,10495), (26557,15644),
  (27067,12344), (27967,18622), (29077,25367), (29759,5438), (30103,25757), (30869,3151),
  (30983,7541), (31319,18149), (31727,4169), (31907,9484)]
private def A1 : ℕ := 0x9ba92d26545e8ea5b1aaad39259a31c25634eed4f2eba99e5c0f89fd2ccfb21c8eed20a635aa51b5b437f2c647ebfbd3342d26b8bd388e7d6aab6576d64ac9cc3a4fc5ce556c757b726e891107e23e2d6c8720a12dba2e8fd170b970f2b526d2a028245e952d7d1512ea81beed72bb2daa455e42b
private theorem goodA1 : regular A1 := by
  have value : product A0 blockA1 = A1 := by decide +kernel
  exact value ▸ verified sieve_sound blockA1 A0 goodA0 (by decide +kernel)

private def blockA2 : List (ℕ × ℕ) := [
  (32423,14720), (33599,14880), (33923,1270), (36299,25482), (36677,29022), (36979,2712),
  (37879,29693), (38639,31809), (39719,29923), (39829,32163), (40253,35591), (40507,5565),
  (40829,2203), (41183,17738), (42667,24901), (43037,21004), (45949,5069), (46957,37222),
  (49459,21603), (49613,10286), (49927,48844), (50087,46538), (54013,24170), (54133,9689),
  (54323,843), (55213,247), (55219,22818), (55579,25802), (55933,45114), (57149,40687),
  (58199,28067), (59557,37328), (59567,25336), (60029,39226), (60727,31819), (61223,40146),
  (61559,11075), (61603,37376), (61967,1451), (62639,36578)]
private def A2 : ℕ := 0x24a2a607af61b27e10b62b00684558aac4ae2f5b1ef45e817eafe9c6f8475b09b3b089d7b1fcf8e144ea8062b6c89a0ab83c9d7dc5c1e6f936b930908c333522a97008a53023e9d26ff99fb7fbab2bb0ebec34f888a33cd07ce052fc77e80ec937f30288bf2129b58995c3836416f013c58aa36a9980d97a4a4ee19feabdb5a5edb8d65316562f7b611f1584581a9b182d1f5e973a71ca25547acff2a40b1254d1aaf13539f4eda03e41d50adb3f05e615133bf7255d58c49ba779c806292b93e13a9
private theorem goodA2 : regular A2 := by
  have value : product A1 blockA2 = A2 := by decide +kernel
  exact value ▸ verified sieve_sound blockA2 A1 goodA1 (by decide +kernel)

private def blockA3 : List (ℕ × ℕ) := [
  (63743,27794), (65963,57730), (68053,8263), (73907,6125), (74419,45260), (74687,17015),
  (77279,4350), (81013,79163), (81043,60282), (82003,43384), (83663,31898), (85333,73790),
  (86269,51166), (87277,42), (87557,52126), (89269,62275), (89527,60723), (91813,17666),
  (96223,39879), (104147,20476), (107077,26168), (108863,1938), (108959,49935), (110437,85014),
  (110479,71081), (110597,64138), (111869,75851), (114299,22203), (115859,64095), (115987,15290),
  (116923,72357), (116989,70663), (118343,36660), (119159,2220), (119627,101212), (120413,15149),
  (121453,6458), (121949,62657), (122839,64717), (123547,109840)]
private def A3 : ℕ := 0xee62bbd00fb8cb3e50cf1b310a1bfc1e4bbf8332436bf0696845ffc8c9b965361f89d0f379696e34632586fa073eb3cf4b81a30829ce390703292e61ec1582a567591883c7e77d1930aaa61900977d57ae0a41a47f5cd0ec8854f09d3d1763cfa95782588927198a0de1f933ed35bb61b9b05d6c4552853faeeee7d25c592aec48c5b0e76c11333e47d9c5abf91c241130b1a59d24630aa3384db0211a988d562f5ccc72916f4359d73a316ab65dd31a1c6315e5dc1b9af95eb9bb4d662cbbdfdb4878390f8b1b2eb1484da7e50001afac2e77474054cf09458ca2c263be448c3822c69e63e617309f41b7c17291cb83bf97c044a108c6ca17a9a2a0ba6362ebc40002597b029425b65c4f40e1412bd55be662a809
private theorem goodA3 : regular A3 := by
  have value : product A2 blockA3 = A3 := by decide +kernel
  exact value ▸ verified sieve_sound blockA3 A2 goodA2 (by decide +kernel)

private def blockA4 : List (ℕ × ℕ) := [
  (124909,40568), (125959,774), (127037,97966), (127487,54665), (130523,100733), (131927,93328),
  (138797,1602), (140477,88228), (147827,19140), (148517,59083), (148957,93883), (151517,43897),
  (163573,100939), (170509,47050), (170669,25765), (172589,47238), (172853,72623), (173783,40528),
  (174487,31791), (175349,169341), (177763,30447), (183797,154355), (185893,44336), (187877,104620),
  (187909,108572), (189463,92489), (190357,78335), (191227,141564), (191339,76892), (192383,125140),
  (193243,21014), (193327,181829), (197837,86502), (197887,139780), (199109,11356), (201589,141314),
  (208379,82137), (216347,191322), (217727,121996), (220063,46569)]
private def A4 : ℕ := 0xa0349a9542e57a3ab68f77d7e481440ce89d1dd41b3d3ac37b9953a411a11728073a9faaa7fc6234515678826db6ab833e337c32186a210d5137bd6bf8a659699935ebb47c03948dbae11c6947141c6f67618535e7af4b4c6ba68dc3f5a8302472ae7cc4207df451e3bb6a736a6678f5551503559ae77325ee1fa36dd8c15330b2bacf88907c889dec6e2e5afe512256b3f710b6f029024122b9641af6e139b0961c11a545dc2e175af2b3029a7e8262601ed7b2c2472a4d7146e82ac51430fb16aa1b6d87d0a2d66cefc8976f707e7762c93948830f773cf48a22367555d21f77978645773cefdbf4becdd3785be13b2b1f325806f9f48e095be1f468b9cb5618edddf6bdc3d5f5d77f5ea163497aca5f3b7f32f1449d34521202322b8c10b37218f12e9ca8478cb04c849d107dd77a007a112cbc6025fdcf79804fd998b49fa8b9384e80c9ff046f065e4c9a3cc4d372ea0e402f9bc76e42f6e7f1acad517c0bae9c25b85a9ef22299f2db
private theorem goodA4 : regular A4 := by
  have value : product A3 blockA4 = A4 := by decide +kernel
  exact value ▸ verified sieve_sound blockA4 A3 goodA3 (by decide +kernel)

private def blockA5 : List (ℕ × ℕ) := [
  (220877,11462), (221719,180010), (222317,38601), (222347,171512), (230819,188126), (231533,207408),
  (231719,152977), (233923,125156), (234947,199332), (238229,221762), (238237,155480), (239357,179709),
  (242399,102052), (247099,11427), (251917,244896), (257783,121683), (258847,46656), (258959,223962),
  (261059,88854), (263023,165795), (268063,147178), (281069,44379), (282253,58816), (292759,180099),
  (294293,234331), (294893,71859), (299317,94815), (303493,11147), (317789,231946), (320477,177252),
  (324053,130698), (324799,49649), (324949,319161), (325939,164849), (328277,164881), (328919,100931),
  (330853,45103), (341333,258676), (341339,204954), (343517,96632)]
private def A5 : ℕ := 0x39f49da51a5a37a813edcb65add6d90c82671bdac12e9a40b70796275d5d8b7ee9127076f9124989fd9beaec6b364a31ec5287f8a9e8a0d01e94871d2ed053c95708d611f48cfb2e2234e42dc372fa196ee52a56f40b4d121b9047633ce560f1a3d84b80f87758d846bf0e58d9638e570a46a5c8b8a8965e810bbf615286ab38e745d88e2473897f6720410cb49f9519abdfe8d11ce6473e80842b8a4f1a894a4ec29f29e654da29878f3c0ded6920ab5951cbb2eab4bb9c5c4411652ae9bae38db66ceea1b9ff5ce20eb3dbbd48428ee0ac9982570a3602cc7bd6eadcc40fa22e2e42957ebb8f389a37548ebfcc5a101765410fb3f6ba5263dce34fa6dc5487b31c7e7090bc7810259ab5aecca0b18d21e806ceee401547b3dd788af5774cdd0e1dace192f737a603653361ba843ad3fb4989d261e99dff2e77a30caedee20016ba5d0feefb2bc6d6d5dccc272882e1168e3d11b0bd87e3dc535e04df0f3b1aac583f56c2f32e1aaf699b10cc4b1421b6a1b6039f04e16fd61d37c46b19bf6f6161a1d99a72c836dda2ba68582d66f37aea6589e65ee3429688c4e608c168d3e0c8081e3434a114bfbc1d4c61b5f831b2972f4b11744006d3ebcb0b0836dba9d208d7b1f1e39
private theorem goodA5 : regular A5 := by
  have value : product A4 blockA5 = A5 := by decide +kernel
  exact value ▸ verified sieve_sound blockA5 A4 goodA4 (by decide +kernel)

private def blockA6 : List (ℕ × ℕ) := [
  (345229,36476), (345707,344027), (346207,154212), (347299,54441), (349109,52444), (349483,9217),
  (350699,151017), (351053,62675), (351079,119356), (355027,210330), (355343,658), (357109,122662),
  (357503,132208), (358109,216500), (358277,310362), (358879,241071), (360187,129627), (361237,47397),
  (362443,290321), (371797,100015), (378179,276250), (382979,267293), (384973,377296), (386647,6997),
  (389047,318695), (391999,258745), (396547,195665), (398219,271202), (402767,113471), (405679,285570),
  (412807,145146), (414779,283915), (416389,294880), (416963,199587), (425083,106196), (428663,273425),
  (432167,415981), (438467,165912), (440987,23127), (442573,56723)]
private def A6 : ℕ := 0xa791f6206c5e13d85ed546d9554f41e421b316544cd8594a1573520a9d1b666aa055a8bff0ae5e833092030a4ecfe1379b90f553ddff26241aabdd93bb15ad1b8d5e9d75418d7fa7b97550351eca25eff4db55790e60514d25f60c3ae7ef1bd87c77876fcf790e0ecc9c263c5c915c5fe1ad7d1c1fb7f15e731ebd02cd3f9640a3550008ad7b1505efd5496a5c201ad81c9b893f15ce50943cb99969af0e52c14e4021871371572684859281c5cc74236a2af8e04e0384c65be163548e94248ca4a915f925e3d0e700173f8c602030745c5d3cddf6dab84574543591cfa7b26816a960c6bef7a01ec54da1105c67016e5d8117895a17b463393cf190739954dbf8d8a383b09d97683f18b520f470c0c98f14455a6996d7e5061430e07ccbe140a2d1ec988ff1d9ee5a0e40bad6b503e81b46ac2c1cd6ac713601e78e8782a0e4aa7be0bc3c5730bfc5db570f0ebff61baafab23da56bbb0cebb6a8f2aabdde9c37e26037e55380b637c5ca03113d0673f40c581d2af6ae7d761528f78d2a8d51b06fb9ab3c8205cd68eb5abdbf593228bc2c07be07b109641a67ebc2f10dd83c63819c68db7037514eb91223beaa7fb3db746694a8437349043e08b2037d2d6a3c94aafd027af1bd7e7c20f1ef198b6082a709ab1d479386b152454dfa0c6a5d7a6335b7c8bf13593d898d4252ca37c4ce614fb1d70c4b35c39d291b68ac7ad09bc33b26fa8bf261ad523c58fbb2ead299f6750bc20d2c1abdeac8b5a3b7ae5df442bb
private theorem goodA6 : regular A6 := by
  have value : product A5 blockA6 = A6 := by decide +kernel
  exact value ▸ verified sieve_sound blockA6 A5 goodA5 (by decide +kernel)

private def blockA7 : List (ℕ × ℕ) := [
  (443437,339949), (443749,270837), (443759,89073), (444179,366582), (451039,213194), (451823,288603),
  (453923,357631), (461639,175139), (463949,14961), (466919,158406), (470429,294221), (474923,301314),
  (476683,149699), (478739,64627), (482213,283141), (491357,253191), (492047,315953), (492487,485054),
  (499637,472376), (508187,327809), (513479,220320), (514949,87064), (516179,63882), (517919,433092),
  (518083,435417), (521519,174572), (529933,479833), (530293,471176), (540677,495181), (544099,103427),
  (556067,328228), (559469,247513), (563543,365633), (577147,533532), (585517,210617), (591079,227957),
  (596779,246495), (605707,98841), (626683,312415), (648107,301764)]
private def A7 : ℕ := 0x3bd257cdc9454c512bec57ddd5efa22cf14eaa3f7faa18135df3fb3e258830bfb46affb1ed56f76ede76465a98b6f882a02c6fa7a413a835368d6337fb68f80d4824cea95f2e83db2ba8551582bba6535f592bb6e8a21c9eaea48b2505577e93bc60ea62e65a0cbcbe1192a1d45eb5f2ddc460363fc0d81365b20e1b157c8e9d0232be8d19d8851254b511479c60c07719c86839bdd8307c572d0627783405f4e9523be6cf6164b23ece22ee48922000e3538785187e66821c6a9114151d69e818b1ad0a3e9c02036e5c30fad7ef5798e099ab7b2605478d9f9a87b597a3a7042cc9e3226a91460665b2b9538ed345a87b47621f599f0088f5f88433f479c9004e889691e7f3ed3e095dc61edec6ccf9780c6e2f6435f4c96cda946e696b3fc06d8f5d8bd8391fd97e77c63864fd00ceb4011da1754dab0528fd788a70bffcc5c28c5bdceb9f2c3f1abc9841e51fb5194c955af21f7e97d1d6822335ec56afde1e3a339b4c44e42fd63e42dda250b3873c3b2f5195260ad460dd84c131fde151bb7dae5f32fbb9d42fc2d2dc6e94844f380d754da435d0ab1623d2294be1bdee47a61a9f4a8e6ca3dd4fdb5446a49c5b1198b0cf43b4050c74a8f89fbe19ea08b348dbb911a42290472f8e9585ef5f2fe066a28ee0ae26a6fb852375259a07a89e91735aa2860033afb051b970c71b8a43afc980597721088b05789aaf63775bf0b7495616aeb9da5394835a780afcc6306422eeb62dc375be37f5948c8066a82e76822faea402d36a437233a9beecc36d40022ca9f67c9a57f18ec6afe32b1e4d573b1aee7a78eff3c7fdf061536f00a2e3d112479189bdaf3e6d1766d09758de6b180fb1fd94faf0b7af5111d5e18ad2120c9361bfd5484b5bf86effa4c268bb35
private theorem goodA7 : regular A7 := by
  have value : product A6 blockA7 = A7 := by decide +kernel
  exact value ▸ verified sieve_sound blockA7 A6 goodA6 (by decide +kernel)

private def blockA8 : List (ℕ × ℕ) := [
  (648229,637252), (649039,114145), (651877,584497), (652493,55749), (653749,373025), (654293,617289),
  (658589,226064), (663583,373412), (682037,284883), (682679,352363), (692413,527424), (692963,34097),
  (694597,684075), (701219,615573), (701399,649671), (702349,42698), (704839,212850), (705559,550141),
  (705643,699468), (708899,110307), (710053,121054), (710527,345035), (712739,343544), (714949,177218),
  (720373,112589), (722479,642240), (723319,309753), (726619,224009), (741283,410897), (743573,588835),
  (751637,182261), (751669,13931), (755539,53239), (755717,413227), (760423,351595), (761429,718979),
  (763613,24719), (767293,304540), (774173,204158), (774229,235381)]
private def A8 : ℕ := 0xaab94ac828ddccdaf9f7fa957f58f14bd8868ba9b7fe8fc142b1b1a0bd112626da1353378ae750a5092b6a0ae8d3881890fd2f274807f42cb2c78fd824fc0be87a4978f0f6cb9465786b14121f24a53da93a0c6738ae4675bc70b3803db38a3943dac2e84e2bbd2804fb17d3de34ec0b45dd936c9e5391b1c1ae0b997f6262598102013bc1dc0e10497c7b1c1457c89baec27181c7baf39a1a4930e554530cb227e7d497257ae29bfe848c20cf8ab1371c84fb0686acefa8734f3ba1d19ce95dc4021eeda342c676160d8ed6817b38d19960b9fa29c1554d61a7144ba361e265e1a7539dc0f5aeb09a6bed20cd06c9da60aaf6031804ba9855b16034dcbe12f2f94e19cd879515ba0e0c357dc2031fb45ea4f3e9a06a8031afcb7468054230a857eaaea20de345c3d7b93c12bea38840ed9b9d1113f1dcd15a7c2cdae2bb471c048ae9bbb37fad0f12f96f4a1d7b758976174271ee9a45cd52b58004a4cc277732c3b5b27173cdd0055f1361b4808cc29073e2d74ed56330e27dd27a7efa0c0c0eec3272c37967afa498f319cc1dc1ed273e6ea8d16ea6bb2af349db7aa242cdd00234af5e8f64f361e9155896cd97e0792a4131d9bbfe2ecdf70aefcfab9260380dcf0259086e1218a81b8921a55a9af51ed07f72990bb82b611f5d2fc48514dee510e4bb02444cfc7e02daa7c994540e67446c385d5d8131a1db874bae6ca0b4a0bc838428a9ce1dc969fdad207670701f30578939fd2997fd656b5cebbe5b0a448692fcf2d94f2c15192b33d5df321d0a219196d2289657ebbdae3d4e8387f277c846241cd0749c38010ae1987ace8b33d6ed6aa2ac451d9b64ed76e90b2d2e71611d750c346e9f6263079db307508fb0d9b602d9086bc7eb621587f74295abbb7b71bf36ea253a1d9733221c7047ec6eb059a6bc04ea602a4af19bb834a8c276077faaeba0870cea841d84a28086c4476948822f28c69bf936c52c6ba6acc2d6be1ceac9b0f1cf835bab1fe99dcc2ea268b55fcf8d4282ee51171c8aa3d565b215
private theorem goodA8 : regular A8 := by
  have value : product A7 blockA8 = A8 := by decide +kernel
  exact value ▸ verified sieve_sound blockA8 A7 goodA7 (by decide +kernel)

private def blockA9 : List (ℕ × ℕ) := [
  (777463,620183), (783077,425416), (783407,688017), (785527,644258), (791563,759652), (791663,293936),
  (791899,89184), (796619,26785), (800923,593242), (805559,296339), (819407,229461), (821759,282763),
  (824123,48611), (825613,483505), (833927,307531), (834107,590163), (839203,252305), (845279,320174),
  (853637,576676), (857743,769741), (858427,691703), (862387,278877), (870407,525119), (876947,17350),
  (882877,616233), (887069,706018), (888359,192879), (891103,139363), (893029,727586), (893743,88220),
  (897629,525521), (903163,199787), (927077,904057), (933839,722478), (945733,341681), (949733,541964),
  (972557,441401), (972637,389445), (972679,108067), (974459,588478)]
private def A9 : ℕ := 0x10627aa70d4e94c859900f5a253c2c5980f903d181e0492a833d3d3fd54cb66975afb0c850dc559e5c1a3d16ca35bf38930826b18d5286a8167efecc33c3025649d355201d98184a11c6d8374242c7b1d8fd41f06776601d059a63bc93c2d9a77d1985c654dfd2fde8db1b80d8ddc1cb7c420914e7829e573b7418d08a702bf0464f5296de638f0dcca2ab4675f5df0f4f728441b318da65f536a79a44df0658ef1139c25353310b7de325892e7ae868683eebdd1aabf6379648d8bef061ee2a34df6f0f68f98d82575c6ff0103d1cc7843db9b45b7d2e93469a13cc96891901e8e558b349fd5679fb84c8daa491aa8419e1d536cf471f26c96b35f68307769d677ba2524c3ec74f2d940ecb424a014f133f627208c7cf7370fc90f0b8520c3f91af6578b2be3dbb39ccfb6d94e4c96a645c790371fd2af863ee35fdd3d2e2f112f69f17e5bceabf08060de709e07ff1cfd497ea30eb8fcf66c69c1b890fb9c530fccfa78660bc877fb50e5e7ebdb0042efe104c450bad768fccd82ed29578a79f3b25f201cdcd6e4e3fddc95d0f7e74c92ad755a145855493a4be9a8fdbb9939c8341ad32603d6aa623d5d6c7c4436b843a5b82ca0d9bbf3c9a3940cc03c3a3e72abb8685378a1852190ff973efe261c00450041adc71fb9663203662a28cfcc2192e04be1592bd6c5c5f623358a84c91e6ba29d204e26e7dddab6773a6d76a875a46c4e427cec17dc15d9c3ddf70b3c01e5bb2bca67b0233a5294b016223373a70a2641264c2bf5f71aa5540f67edc85e3bc56929fd2022ced71817f586277afd359dee40d1e849f7a4de586eb9ff23e7a31764c28fbb9e591a482667369bba1294d0b6ef264ac7fbe6c036d0f1b830ba16b5a52ebe188161d07a191921a2cb2a5f851f5cc21d29baf07406d1306d9c33507b3433ec44e0f60eddb470d0ddd3c03816bd8837d7d7b9a03020c7491e4e1fe6535c9f6efdef4466a95cc412fe3bb485a40d67f992e238296315f441d561826d8410092404dc66f41e381627c05ef5dad01d66ba89b675a72e491a50565e673d5605757062fd7492a84b529cd6f7f47eba5b5d3960188b54fc03853bdcc48c04a2c20d52fe6237abb8de19386ca1b0bf5b557e19160df29c26181ddc3d09946c6706e62263e26a2e8fa8fd8d5318ec613343025
private theorem goodA9 : regular A9 := by
  have value : product A8 blockA9 = A9 := by decide +kernel
  exact value ▸ verified sieve_sound blockA9 A8 goodA8 (by decide +kernel)

private def blockA10 : List (ℕ × ℕ) := [
  (975743,340897), (980549,147609), (981439,54963), (984037,813443), (989423,608846), (1003957,573014),
  (1035413,607987), (1041853,95314), (1042693,785131), (1046579,710170), (1048963,285711), (1052797,594838),
  (1061647,201494), (1061869,771895), (1063219,632578), (1063523,116752), (1071229,788112), (1072363,273973),
  (1074509,426053), (1081907,628325), (1098463,485025), (1127263,298540), (1129013,155843), (1141909,925508),
  (1148029,1075179), (1154299,873552), (1172687,1134853), (1182157,92842), (1187023,660330), (1193557,1126612),
  (1197269,399403), (1208117,623966), (1208299,608094), (1214237,1143783), (1220773,1096828), (1223093,1201160),
  (1227437,564811), (1247117,398427), (1249837,785560), (1250099,565163)]
private def A10 : ℕ := 0x9d2b1fbc9fc65f7b5ed28d35ba76a719413a7da298ab49ef648990be2f639207c32b2d2273505f6480a321e0504fb3c68ed12d849589570e0ec46362d5a11803da4c0bdf61ab01c25897e8297f73bad94ec8e154675a4535debdea460bcdd1dea16955199b2e5f5576c2a2f4c35f36d3397009e9839bdd3777139d3d72bb2585ced9c489ce6e2b927b4428fe604023868dc98ce44ba4773f287c7ae3c1143805cc63306d5d0063c391b617b82b85702b9b16c84062e8e535b3ba4395a0d4255ccf770cfe6cf2ad2c8de5892d39dc15741796b946e3074d6d75cf486768b1550d2b37cf484a4474295a9cc44be2fc2284e75c9a9d49245ce6c54a1aa4f3b7424b89598424381abe6ae34c5bbd4b1f5ee7d431ff61e73c4345f17d5abc6713aa7cf8815568b11515e0f72692f4d5c446027a9e30f674ccb1fa9e236b8c7349abe088d987ffd19f9cbf285cce57f8a119fa8a09edd12b56e09a4c147239cce28e38d987cf955a450071a5ca5e50273d32a32b8b925e1b5a349fc12f2687188eb9bdd75490be12d702406643e2860201a9544f2c473bf1f494039f497ee2c75107ab257ca6b573a5a61004267354036ca19ecd414c74bbd2f54f7abd298bd8f197a5ed24856b93027384256abb3977f567031a3cac48b338e8ed3006a10c8b9476b5db7c142b34c1e88048899aeda6e84dafc82725d0ca9f76615b3094a87eb2c4b9f47436c6dd8c21afd1d6bec817d7f4bd701c363333646babbbf41fdf2a31972a6b045b8ab6f669f6bd6f07a666257df57c5f66c9afd83aae7be6593b9db0a7ff2ab4ebbbef8977f49be7c2b39d97988ef6fce6e1a078cf773f5bd944e8cc081504c360443ea31006485cf0581e78ea5f1ba3819c31df46350c5ff803e3a346cd4fa6d23f29c864ba0301daf88911e231843e8909af40c521e5e0134d82c8ef65df64c94fe40a180a18908539d04e572d5e480dbbf3c7a5a5fcb71b6e604f86234c3fb369f7f46efb46a7bf6a462eb4111d0d07a74aad3900cf7a0e0bc7920b9bb2867488a171319e874113a506d4a5e529b071464e3edc6dfa960047d8a0029410af9ef4c53d7ced830358ed72347605cae8d6484e8e75959cbaefd6ac5ef9535d3d5028d1dc55ae5cc7e7b96a3555a296c6abd69a59399bdc9b847f6bfcbc35b34adcdda592b27357473d792beb8a4058395119266990d8917eb9b97c7cfbb1656a514fed9145dd35bbe56b610e85bae1a7783b781e781daecc1c6454166356cae777b3c2f5b6e9decb6b48ea6dbea896db642f1078716d33f4c1eac8af3b846ef616a099b90a2f3763
private theorem goodA10 : regular A10 := by
  have value : product A9 blockA10 = A10 := by decide +kernel
  exact value ▸ verified sieve_sound blockA10 A9 goodA9 (by decide +kernel)

private def blockA11 : List (ℕ × ℕ) := [
  (1257493,1035360), (1265503,1172002), (1269563,865692), (1283573,663769), (1296499,953260), (1304987,1026723),
  (1315399,600411), (1318883,476466), (1320379,1079802), (1320623,53584), (1321927,380093), (1325263,150711),
  (1330603,799063), (1334077,244865), (1364533,674112), (1371589,876971), (1384829,383824), (1384909,1125642),
  (1385203,20778), (1390309,636215), (1391989,921813), (1397933,246103), (1398247,843255), (1399813,313551),
  (1402439,1310299), (1402799,142439), (1403869,1362998), (1409677,836821), (1411117,341014), (1411159,1083478),
  (1412399,990308), (1417883,731483), (1420109,309558), (1421527,229595), (1424767,300157), (1429423,432602),
  (1434109,605232), (1434283,1028792), (1435669,1143514), (1439909,422461)]
private def A11 : ℕ := 0x6a169b05c3d346e4eadf4d938a69e2e28cfe001aef15fda2c09938ad945b22529fd0429fe0e562c4121eb9bc21e29febf125ff6f8041bd181a581e9b6092ca5f823b14a5b32b16c9402dc6a3cb61acfd900db72bb414cbeb9efb54f351c7ba0263f119551a47af5aec361d61863e5c7149c9bce00756a0bd29d292de50cec4aa55740b85ba916db5e453bc234c506b9e2d9f43a5f6112c7974dd541014658d9d587419cbc8312e989168257f3af6ce435684209abd4c835ef2515301be31486c8c18e5a84176e5301bd3bb7f4a4a6117dce80165b4543eb1933852fe42883521dae96e796f03a46a1bfa688ccb22885c5236c6ecf1c5324ace68a50439a94be0daac51b5266043b5ac7599f6c79d021300fd329cde9bc478d159bee362eb0444c4483198962897f75186843831b88bc780f06d658bb9b5076b48232d22f2ef854aa4ed7488f68379cb25b3b2b9a1a91b718c956284922e785398d27561a683ef8e8fe27cb1bef96dde50d1be3344d9c640e582d86fefaa292faa969f6e445325eb053c888b9b392bfa2e4f7f1ab53b098a6c80d5b8a4b6e0b7a5c79f45c95b9fb2bc57dfde951dc7748a5f095c5faa9afdbc72a462520e83efd381da2a71fe81cb16bdb10825026b9b45ae9b44cd0d4a3e7d72eeafa4b01c40b0017cc6c0a17411a0a16873395ac064d1687d6d9aa0054669263eaad0db83928f3eabf2e321b421c484cae0e32140a0eb6d1228bc329f37531103fb4da9f8a0b4736825693110939bebbc9a7d73d06385f5a9f6b8b6a565ede157a12223aeca322160eed6dc8379024e07df3d6a78ff42baa75215ec0c67f33d26bd6f22a3555c791950914ff0976ed4048f9a1bb525301ffe9bdd44a5b70b3b4fadcfb2b0a77a4ec432a22e293fa4a72a7f9cb6fef8ed8d9133a8669ed41b2ef3d21ff76dcaf766e6e3c171391710885e36379ed5b5cb848e282144a736ce0934e2970192cec4b0d5addebbed763566acdc8b119c8992cbace6e36dfc58b110fb6fb46077bffef46cb7c5f87dc405997788d68f5b4601e747b6bb5a4dbe12b5c7b70c2316e725ac889a6f8c7f1bfde27dfd62e5d38a59ab4c511ffe186673b621b9cd92f7c421c89edc23d596d7ed4483a1cb98bba6adba5fd9bb0b5598c1f83569ec675011d464c3e304ecbf9b3b1d4bbc2d58aa18dbe2adad5ef601b18470338cf3f31e9f4e957d99878138bd0fbd43bdf9eb3f28e5a9b88fff487ab77908c503fe6afa89aab435b8b9034632baa0f9dced213bb7638c2e5f8fc905dd741ac9f3193067e93e8bc30e50b52836bc47bb68c5a4a9d3ce1cbabc9be970b069085425b009f1b0906dd263ecae214c0ca347eb23f0d2dca25877605b394636f9642421e8d952e1c725def4f169f960e3311ab589c64ba0ebac8a6243d9f163d3dc47b3dd48b1d824792be5837f8d82cada224f9c526658c248dccb8feef7
private theorem goodA11 : regular A11 := by
  have value : product A10 blockA11 = A11 := by decide +kernel
  exact value ▸ verified sieve_sound blockA11 A10 goodA10 (by decide +kernel)

private def blockA12 : List (ℕ × ℕ) := [
  (1443859,770889), (1444957,623711), (1446637,603441), (1454549,593677), (1457077,479438), (1457437,163450),
  (1471579,16747), (1474069,1445866), (1482199,996499), (1493563,574208), (1514423,1234531), (1524517,35151),
  (1526123,1406686), (1530157,246846), (1540499,104937), (1545059,1426804), (1545587,1474131), (1546927,1084016),
  (1548347,712008), (1548359,288708), (1549003,1374437), (1553119,691391), (1555963,528895), (1556189,1411319),
  (1566349,1215560), (1568309,800332), (1569803,1235901), (1573207,1509613), (1578877,11852), (1585373,1002422),
  (1592639,627584), (1593239,811812), (1593827,694064), (1599119,1075103), (1600187,801588), (1601653,406976),
  (1608379,1537866), (1611763,1164452), (1622839,721987), (1624199,1035573)]
private def A12 : ℕ := 0x1f4938ef17fda90a19ffa8f54df6302a793b1a24cfa304f622752f8f8e8cb2dbc13627da7ad63d855f22fc627e84381ae8108e4cff03c6c008d095c44da5f3ebc0c7a9889bd27a4cca9c9ad8fc220d8bb4d424081cd3403f8f2009ab0fc87619fbaaf29162d73f0c71ea0e1d09afa502dde3f97c78b5345d8f4ac8fee1a28d9f8dec67a507b9610be3fef15b06f260fa8bebac05b976d4df8996b12d19e3b02ddd8db4057bbb07bdd4ddd40ab6f2334cccbf1cc6aa6e69716dbbefecfab7450dfc146ec58354a1dd50e158ea0bb8b0cba9a48c6b53dc33abcc39f513fbdf5957ab8e1710a3119e77300b48cae59c90465098f6252704c3521bcf55f10ef762eacebc233a118b0fc825a86592c2cd5b9fec9a1cd662c366edef2fa82f748df82718dbe9d7bc2402e30e719c658296915ea428fe9534701ef2dba0aac27e3469479d5d8530b4b0e8b2a7070d796eb5e3257a944b2d20b3d42151c097733f2c6fa23517f4411b493e877fbb4cb1f00535d96784f0fe5811b8d1ffc7f48909ec08acdf33e6a00f37b4a88005488c507582c692340b549bfa8ec903e49043476aafc8f10bad11c5549240e8570c1d2226f2a7a4a99cdfdf6ea6c450c4d20ab1f0de37aeed979ae3df1cbe7abd21fbd50bd13c6e1a31b643844dc2ca81ee4a5d2ff8886f0aa37507951cc84b33dc48a8128483c8a69ca0abfeaab2b2e13a29a3ff5b659b8e9f69c228ac2d7343e1dabe8373f85170435800ea217716fc78f6b8dec8366efca1a2048870734f9b76ffdaf8c6c5c1adea1e0fed7ea3ecb95d84d36e8248e4be0646491c47001765cdd41786dedbb244c3eac060c72300936e42fc7dae700abf821f5c60dbd3d3093cd1d6b5b79e1e9e7fd23760d1f6becfac079d348440cb05f3156e88dd6f9daa70d57c1f460833ac7138b5c7733fdb55ce87c1a672d64eb0c3d6ae286a659bc59b05c5f4c14261b5d973d53d65a0320c164fef59bdfd6066f6f5d078d5c1cc96c1fab5815322892ed45b4abd9fd0c8760fc3331d36fe5a9906226a216c4a03a7bf885df8677849f10bbe55ff7bca241d760b24bf4560ffe7762aad85213c297524fee295278751cebddc5466f486fada8fdd3c522dba90f3d35956586d5c029ceb6429cedd63b6abcbd3efc1b04cc9a0f42dd037c93d747ec3d9387abe7501663b03d8c5934aebd37aa219df8b732fd26a54611b8af60e09334fb212dfa545f386adc791037b27ffd833ef205d678c1ab15c8fb3e373b4b05bb91454d610d86d61ac4000c60e2be47875963d8b7bc494100a9181ef816189351ba9822b4ac54d097efbbe3aa856879b99846783327fbbce06b812e8c09e40caeeebecb67ea3c4016c7537f6f0a46cf18215075121baa624885e81c055cfa0bb83776aaff1f86363adfaf6d1df90f77fa31e81b5221eac68ee840ee2c27bba7a85bd080bcc99a410fe03ba524281db6d76a42e7277478cb7c5df05d9f179f3050c1714896bd2ffe4fcf93f0e2946b5126e84bd774871826f16717b0e5f0664318b303c124d01ba0336f98c31fd0df1e4d72ac9b58feb0c7fa1c3892526cc65fc2537b1023bb6f5886e341e1d9f6f728b3aa2606b
private theorem goodA12 : regular A12 := by
  have value : product A11 blockA12 = A12 := by decide +kernel
  exact value ▸ verified sieve_sound blockA12 A11 goodA11 (by decide +kernel)

private def blockA13 : List (ℕ × ℕ) := [
  (1636909,91723), (1639907,1364744), (1644623,722852), (1651229,1638448), (1653919,1116254), (1662467,1458275),
  (1667597,955665), (1668323,1412005), (1674947,439537), (1676663,344950), (1694239,309407), (1696327,221061),
  (1714819,242863), (1715039,958098), (1715123,1182452), (1716853,1174842), (1729687,921226), (1756903,432410),
  (1765759,1449736), (1773749,668690), (1774139,1098538), (1786459,732914), (1788827,615169), (1804349,895909),
  (1809949,1448030), (1811167,1651887), (1826189,1464974), (1829483,413527), (1834639,85045), (1842023,1807394),
  (1849259,1076508), (1854763,1478971), (1900733,1412974), (1906733,860972), (1909309,437875), (1912283,1385949),
  (1921739,1866881), (1922863,1071963), (1922909,1738445), (1925359,371837)]
private def A13 : ℕ := 0x9871f3051635ae45400913cbf8829e1ad5f0e2734d94eb6da812edf4ad64d72698c15804be43c962fe3ae24a7e51ae3c751aee341a19ee93e83f64ff2b583eacb41ea29382caa64eafcc3e1617e72a2701cc81407f0f9f209dc2d4e5b4225b27eaf10d69767e53098766b0a3390577bd9dffdc037f80d5952cc7820d55a4b0eab02c0bdee3625c42a6fd3b12a32beef2923451b0fab156c544aeba95c14cc1bb662dda125010c8d18694930d01720f1baae4f464ed2b14917e0fe476162f9136c2afca2b698c90a2520af9ef9a6e46fd393a6a9ba32a3e99a67f840977acde340cb4079c9db853d3e54499aedf5387dd68e97ea890c9e315d9ee7a9c495b18998dd1e5578010662f87999656871fe129671689c2555027e9c2b3aefc9eaed5ac1b717da5f67116646be97e2484e6a65fb6697c81a5c20566ce7280702f64265acff4de1b49e51b14c37d73404b6bfb6c221b5c5e833122dddf388cc0d4c45130d57be827a2433a2408496f745dd69df1fef687ff41dc4a1db8f841426f18f1becd1dcc61f23f3afcc1972d65d68a1989e07df77f8eddd0032a13d71654e19972db625380c11755d2b9969fe57a3bb227237c3674a3d6ee30140b788aa79cf9e9b3fa0894dd5ff8a22ec81cf960b143b9d3aaa0adb6bd41eedd79d17e45cac812356aa189b07e90809f583cce043346eff1d44cb64b8366a42e612ed81c61bbbd917ab2e4475681c795ff5f516559f537f7d79c6b727898244c7bd5b4f6a39460cc59902ee15245838755b7994d1cb47e03032f28bf35a597fceeb5a748d22ea99b76cb2ced5bb7031ef42d4646b4649c4a5afa77c5fdcab3011330af212d816adf40a2f843fea2b7a05ff62ecd284cd73ca3d28d10005074b8cc13d0f5a3126d5a7803ca83b4b2cf956538856a8abc0f0bed56701e751e0f0fc8ac92fbb6a9fd44c0576d83a1059eb6a51f9598f3f8c56f9a71a459874336da05a217436afb4896fbca1d2a377c8c9c7e01c4292aa0a492400b8f9901a4bf8e5187bb010d64198d10793132a504cda73aebcd92a2eef7c0e69e0681d961dbb872649c6068c56b7c1aacc2d49dff255b1dc80050d26a5470197f4ed1f95036a3e14dc78e9966973f0c7add38724358379f09c048a69dad10e848dd042dddebbe048a35629c6e6d9315c48a804997e4abe09c20670a978b4dfdff1c358c94e889609f37d9f45d415a43b74e22820eb7a14cb19e262ce747e134292d15fbc76bd07f52ae49e829b2ed0a0fb8c5678a37202e4cd475c1ba699b669d867a909b67b3cd31ddf649c5bd964c3b6ad19a788947378fe043a7105c05c3072db6b5496bf01f111b49de2801226430216dd8636f407d627a2b31f44d9ad25962b99200f5011f9d327fe1127db0e0885d9ed3f726f2cf0f83faa0079a3cc4db2789437d744728c04b47670ae694c05f445c800e7f7a44a62d85c10238d9ed4cfc06efb2557e5b651cd6e3cf10a54af6fb082b1566e5e8bcef2852d05123740e82b090d67b49a55d666757a326a9f5cdfc800ffed86a73f67cedb5ef55e0168e990ff208eec664f74709ab4cfb61d9086419c68a626151c4d0b548a7c1de175af22da43a9564aef42ea6034d0f0b30687d5aff88688cfc14691520da8e1376df161b6d1c964c9ad22426f738437505a5920e16fcfdc3d9662c23a82e6d939d95b653a17d1112023a11fa46f65d252bfc17a1a619f29e590fa72b72fd667079bf02a3eb8c195a7cb6455aecb
private theorem goodA13 : regular A13 := by
  have value : product A12 blockA13 = A13 := by decide +kernel
  exact value ▸ verified sieve_sound blockA13 A12 goodA12 (by decide +kernel)

private def blockA14 : List (ℕ × ℕ) := [
  (1934869,279706), (1957477,1139445), (1969949,710755), (1973509,1685338), (1976477,1669389), (1980227,808966),
  (1990987,93273), (2066789,1928570), (2074243,1686837), (2078887,1661649), (2079239,1501319), (2083733,1188433),
  (2084179,1707166), (2084333,1472693), (2093303,1907098), (2103613,1368682), (2121239,807797), (2121253,1128728),
  (2133403,361166), (2133463,225147), (2135909,1262973), (2144783,1804439), (2153699,1704566), (2171759,299914),
  (2172343,1348793), (2176397,2190), (2206709,1490339), (2224517,293774), (2230783,1210009), (2243333,498275),
  (2256469,460730), (2260493,318170), (2267149,429438), (2268547,1898752), (2268853,1226517), (2273333,1829135),
  (2276669,1740788), (2281567,188195), (2288119,400254), (2290643,1311518)]
private def A14 : ℕ := 0x14ae0ca01791a54def04c3888e3a55996082c4d7eb67a02c7a360be45c1db5f4eae409ea33fee75e46a396b64246d2721a5aee3782329b9806a84fde87f8fb2d398d224dfc604bea20c8ae21220708e7755c192aae3706adc4f391f704a02581890e0930d0aa92545abb48f66ca970d99e9d6cb36bddc94960393fd6ea45026d949629c7ff639dd1952c12b0e9f32a8b9707eaf2b2e2eec04c9706190d053574afbe17b81e8e87d3bf415e689e47e08ad6d2fd5c91bc84db64e06ccfdd0c5bc1cbf0601a884dc42a513f411b124af4a45ec6b0b1750218cc1f7c9c1f916512401b24363f98a5bd45d7871f5b05dda301cfa8236828a0d37abec39991b03c5f6fc114c2e6e0ee5a93abf6c3cd9fd9e155ae02e3a607539c59992f3bf3811c7bf738ab66ce96fc1eb69c92fe9e180ee8e4972535c2bfbba01776846273e8c72ba84874b0a486bffd1715e8efad93250c90bfb2df6623a475abecda2c51aa7764681690c0115446ba1c5762f7093169587adddccc1803ba450233c0f415b036ce1e86a91d114d0b56b8279cecf024ed3aa5c45770a690492974222d1d41d36772399e117f3bd8d44b84091c6bc89552ffc97f454ba858f1552dc85d94d153e1af035528daa5e139308ca2889a1bfd48f31978b1873f0965e570c907ca9a85e4e14ef0292879913448a28e5ff7e1a2e8c5867d9bbb802eba714c09c2515e06a5addc81995541ee2f1404efb0658041062629601f82849f3327105630322d19b3d6d0e1cba8b16dfdf563a53bfcf527eb5ad731a4a812d21328cfa2a3f426eff886cb8294858b5d82935e7a08613a1df0bcf85f4e937a21cf190be190a46ba72868ebbc799014a43543d0ec690d4a13f9cfcab52b8bce85398866dc6c0ab3d152003aa7a17ad3d06a50687669eb8abf0bcabe419804d478512887110bcf0f18968469783d74f88effab4c9579f328e968ddab45b4b6d286ee28f15b1cc3310f1dce3ac14cac96148fe39df1edb1a5d82d05fc00e972da63b8275392058d7e1757ee848aeb19676a984de50f0fec9c604459cec7bfe23e1131d87ae2c9f73280dd164dafd13d8f7f6e5b462ab0ca2fe64e8a90615287c85b473e3e7063972cdb7b07d5232771acab74cf159cf24d32359975e1ae7213cc18f47bfef3ce91d94175a84b19cfbafcf39654907482fad5ef2a9f5dd8a2dae4253471553aed3bc09874797dee1f2587e218f8c6e92698d397e5c81150b55ba4c831d4aebdff57bbd39fb53f4bc8891999e35a2524ac27924e120356d95ca7591a2603157adc245e98d5d9c6b13b57c6f11da44a62291538dfc4b2f9fe139cfe39103073d8dfdef281d0c9ac93ad61a5662ccd65108ad35df075315a027a8c6946c16e7ee2979b7751502e5db76f9285e4921615805111e6c413f296f51960db63ca8dafe08b5cbb5b0469a32c4ab2efabaf13531a205e1a9d0f1e7c8616cad5514ba2df8a85f47339f7e4a6fadb099857c42fda161d2623ae7e00a1360d41c620bdc669261b71c35203cf4ae1a3b1e2fd39841c990bc4850c6952ae1eb2211a12e27d9f9c8dd129cee3f4014bf6b27137453bf86ed8470640bd73f32b6d151b0c224554dd583bec40caad25f1b22bc3c42d795f0f79a428eb8ef35f17ca9e5d59a0a573cb7720959eadf689fce085508d2fbb801b438a8cd8792f698563734df7c7c47ace30a625b72c422c6d1e041c8bdeb7c6fea5c97d9ec722584e975b4299760974659d9f7cac2f010cef48eb0cb25dcfcc1b199ba310a5e11904e640b727712791acf5a24876c77e53cd5fea872a8ef48c828f018112d187824b847d038b951f65cf295ef289fd4b7732971c15c82ea59dd05ec71ac4a3b6d5c1b7666dc4aef7708f3263a0970dc6d0a885f78cfb63a471
private theorem goodA14 : regular A14 := by
  have value : product A13 blockA14 = A14 := by decide +kernel
  exact value ▸ verified sieve_sound blockA14 A13 goodA13 (by decide +kernel)

private def blockA15 : List (ℕ × ℕ) := [
  (2303387,843072), (2308589,951425), (2308597,648424), (2309677,679287), (2310083,1107235), (2310277,856365),
  (2318917,1542087), (2319883,51004), (2349499,2218158), (2350219,2150439), (2350883,1979626), (2364317,838956),
  (2365603,1683072), (2379283,277922), (2387117,2073510), (2388557,80176), (2400259,893338), (2404613,335936),
  (2415533,71334), (2416247,2191393), (2416597,866989), (2417717,26165), (2419069,1704099), (2422829,2107877),
  (2427587,1503539), (2435189,1209277), (2443757,1774662), (2443949,835247), (2444359,1064261), (2445973,307958),
  (2447279,1720457), (2447579,105819), (2454007,424022), (2460407,740746), (2462699,557566), (2474629,571015),
  (2474687,1349704), (2480843,862125), (2485939,1060843), (2492023,1537395)]
private def A15 : ℕ := 0x12089ec6051a90fd033e3e9133038351ba57bdd3479888d9158d9963c0fe1ba8c2c16028d9b859bbcd47efcbb85110d371bf6175974da224bfef73345e8a8b74da5ac37e5d62a7f58c38e63e4432738448a791300fe018bdb1ad168f989fb8ce1aa25902e0eb1ed4f1f64f237c422105f50c0d0feb9f83d8f304d22eef629a74b3d6a5d6fc467a9dd3006e9a84e217c6a25c960abf3fc90b0bc6d372d0f78867e8413ed8b4f1493cb6684b3574095a4c363178d507eb818666313c5787ab8e2d20131eddc2eff479e528afa09c25ff849bd9c04badfb6f3108ac7a0c018005f4f0b8e78ad849ede2d32c43f26ab81a0423484610f0674fb467e75184515f8cd9d1e2a3f095b8c6a513f90bc3c43527083ec958b30dde33d7360457d32b69092bb7cd05b28168d811d4c377dbe03ef0e9825a67f66a845b505ad2ad14bdcd1a1385fd46a7722cf8327fe8fb62374b17021cea947267604d5acab7ea5b5b5c27e0e41493317e710f559719796b49ab4472c4900a9a0ad0af945015cf389e45eb5c6c0ed8daaea7cf94665a19c2a663933427b424a29841e4c37dd2405f3f720bf1f111b98b073c01880a8929dea63a4441432224b0d4da36eb8adfff7292b1ee1496bd5c9477a50dd3417e8e7c5b3c661955cb8026538bb9db5073d2200e9e7b4b99021f87cff4f746df98ea4b2629589b49b6c8b0b165f1e2bfe4afe716e1542125171b676c04dc42f5bf3e5f30a10ad4ed8246cd152b5148891c41e94a7abd16031007fd68e468938bba11f38aa4564c5540f2e8590840aafec1067502d70a1fd8d16079f915e3b11b658312b135ee4756e4f62001b8275358deba4dd61e0fce9dee7f361038161e82433cad471f5e7d09d1d71fcb91385e068601f96a2ca813cbf041ddc4cc530a5a075d406c758706e9d53d7762d237514d28cce2f5c8fe1a8b9546338924562b875a76c58ae8ab2f04b762b0f607265d463d1deec1c5af8a04465ddbe03b3ef4f3884a80e76990bc4920712bb87db163077e2bcceaabef19929257b93af429ac05bc609222b4d6ae19b23c23ae75ef4865040db2af1f03634701e5ef07f45d97f29b150401ee58a9969f14481f6db640f698c75cd2ce5eb78c2f90c79bfe5fc7e4d4f732600d1cd8bf4d0d9eb4940b80a2e301bcb2070b9ba9f81f83daf192cba39c7d518effcb30bd79699ca1018323f9f027e09fcff9456fb147781d0266c3a4925ac2c9c29bc6507ad21464ffe3c406f501250e4d9e1cc343e471e21f44f034005e06646506e675768d13739872170179c99b76a4b7b5395be683613172446dbab5a984194d2cccad952c4b8fee68288fd5727c494b76094bd792c3eb815694a3efcd80cc8f8304e06470356864ef1d16775c8b315a983edd024f7021a18bf255060c1f669eb442b74560846b20f9258bdd0db112288cc56935ae75d2bade0cdc15fa4b2e375362a3f0e26e3a850381c63ea3136f6ecde47156920b8542579caebaa5514900f7139943f1fabe1e5fe306e776953d553ce86a2ee0c1735d3ba74a9108d36de3d7efd6884471d2e085f635eb00ae5404bea05327a0d46a6b912d1f561428908c04ce3a597b40025015706513539baf8a1680fdfe864b9e281548f588d69380eb4135637c220a5f0a94845733771e7c406f98e72dfbec9c70d13d36ce77feae884a119c5d615ba0212cebfddec85ef808aa7c8aba4a80b51e49c6765d6ef9f453fce3f1357a8ed706916ad9f7f3db04dd6e508a2a6a386857b9e189363a35b5720fbab206450f3526a6047b05e2742f3ae9e424f3b3af2cc248c7e31d10e4c48d0edd0a55787f26acbb9ff578b931a96914dda0e7657154becbc4ac1c182b8c650fb68ce594c67bf18692a1ad72d98c688dd88091ffeb8f6b7e93b375ae90f0cbb197b6abd1d119834a413c4d235f90e891f92bafdb678b7afe64b3d20b22a53cf2900b115f0534e73ca214fe617ae548cf14f43696cb520b76951c2c16766b182cead777bc61f2bca0c5d496fc7c0d45f47a404caa90f3d51668e7e1b95686b573b9bb
private theorem goodA15 : regular A15 := by
  have value : product A14 blockA15 = A15 := by decide +kernel
  exact value ▸ verified sieve_sound blockA15 A14 goodA14 (by decide +kernel)

private def blockA16 : List (ℕ × ℕ) := [
  (2502527,2395046), (2529607,430894), (2537237,2502496), (2544907,5089), (2557813,1398364), (2563079,109560),
  (2571979,143134), (2588303,2091913), (2602573,201873), (2607509,1601894), (2630839,2103855), (2643853,1899085),
  (2645917,1593267), (2655439,1013956), (2657327,2581297), (2664539,655212), (2665043,1748099), (2672309,2584076),
  (2678747,555962), (2683717,1349726), (2685523,2398856), (2693363,594106), (2694623,2427985), (2707979,947686),
  (2710933,1918262), (2715623,1844680), (2724223,1806729), (2731819,450348), (2735323,1337885), (2739283,1005957),
  (2744003,1966012), (2769719,1412590), (2773759,2331041), (2787527,1526416), (2801509,1837966), (2805923,19004),
  (2808677,1325174), (2811197,86254), (2830439,2659346), (2841493,1771959)]
private def A16 : ℕ := 0x51dc13552c87d359a8adce5b512050e2caa5174c64d1a60c23bce2107c1471f550b94117cf26143686fd144b87b178c69b76b20bca60acf6569181f7a70b0724c16d0ad582fee5fcbcedfb6b28e7c231ab1d2f37358f1c7eb3dfb1ed0e39ba592e6c6ed1824d819fe388fcf6f5a732256f5ce87b3370b27789623c386d79b48f3feea0a52536b434a40df0a5579230753a2e8a41705007c906357616b7d206f0cc0b3c63cc1f0363fb67fdd0fa8dd72c08ec7bf49d56ddb415dd1211cf09a2455fb24d418c46de1ee1d88fce25832620ad73d1c93420be8a7a43683d7354cef13510dda1526b9e04d35c2febd993d8fe8edf2333ae9847398dbdaf7f14c74cf7fb409259083e019ec2bdd87ddc14d4fdd26fb0334a5c84ab1ac1ee814222e8ba292f6ac0f53198443ce64bf2861d1a3ce900c72d5a5edc7664ba103f64b83baec2c1732f84c6dca4de80dfa4cfa0296117710be33c3cc6f090df24de9f9f3c39f794b59f1a5e869a01f7d380773202206d0522444a2c474052fdaffbee80135fe6bcdf7b77861f203fd400fc221cab82275e3987bc7edd9fae053ffdb148c21488aed28eb45299ba8d4d010b27c22786dafabc639c06b5fbdc95b4d7334d2d4e9e2ce931afd626ef7a676b48a7a094a0bf111823d2bba6046fd38bac60172c0932020d9c9851fa8ce0c058836f7e45f643a2de031a7547b09a2d3146c86a5bc23856bc2f12628985ecfd65e2b8e4562020e57e31d4a3f72ce0bd29a7a3fd3aebe425a5951bfb5b8f38e4d11c44ec0eceb747ee36f49075fb6e506a2c1772383e27c31f8915af02422b2fd2cbe90342e2a9f6df5d5b8e6da2bb15fa530f48c3410f4c9d98c06cac53476837f8e013590e33b3c183201e6abc1b1f330629e44d8dee6c0e2676f070906ae13eba2c15139c17e881f0156757aa69b554d7c67e5f5d5fa2557461ed7d7a312b15510fb5215754fe7775ee2f7847bce88e1dd8d14dc8751f9e23a36495eec98644a6775f346bb6fdb39ff3820b3c8a2b4ad8b8c0d85d693a8b6e565aedc360f7b2652da013215e1e01d8eb86eb2b75885176346b56e1ee434825854c977abf6434c2cd5ff06aac55b7826f9977b745e883fa1d126dadf822ce35725456a211a970379afcb566ba1c1de720791e7c932b982d6bc11e9d11c2318454a0d541c93011cd8920331e90ac7f7366d157ed3269af8483fc95246091fe48d2232008b87d0e5a36afa536e92dafa7761eebe075739d926b4f21ad17e9e2d9977923f6a19bddc439207d2155c679bbf8326ddb8528e0961bda063c83e402cb611c801930f50180c2fcaf0b28c49d06fb19af7232a52cdf71d28f290002af557abf29046f67a0a0db7e034075fe15a0a1c3c6f8290334078b93dff176b2ff1d0a177e58daed6dd080c3a20ad2e95bc71b9962a57076aab8b4db335cd0a2c2450cc0031271239da542dfbd610bac53a46e637241a9314b5cf7506f5575795d7b9f6a6617db638bf37e41597b941ad8a6be4ed57d2cbd3244aad87ab97bad7e03e88730b6072ac8a5d86d1308afedebd7ca8f23f5644fff6f14f101dcbbdf60f1c6796b91f2271f778225a9c4e2c6017fe1358e303bb7e2e8639df588cdd6333b510ea8138c172ed02f27fa6759af481f96ba15974c45e60fccd432c755950cb3bd6a60c8c1916855e414889d853142acc09eb68e976a612d6969c203e301fcec66229cee8ced5600caa0aa9be43fc7e64dd9f9799f01bcd1afae991a61be66959496091ebedfb61ef5f78edd6d0a2c9ec39c733cdaa619af4720bf02b6b80e46647974a242e7147788ce8970b34d33cafd284b1dcedd6d2af5f918abd02c24da14c7b21702a48c3616540602321c1c3631367376f543754dd869030593831dcf75d1e6dd34d6389b3fbdc90bf5e0a5a21ffed54abee2ed36a9ef560de647380540275a168e96b0c68e283887f69c424bbe16d43cc2f0fbe95508683f975cd98b0dffe308d1d59c660c1b0784ebc032f85d3197fff04203f09aee8a50e22ea525668b1aecde61ba0a9a156ab1d8c45fcae683bac8b1e2e3d4a5da338d3e6ed8a1aa7fea8e8b6d1ec2d05f9e627e1b19046ba9a907a9bf63265ea980f2f7497da1202d44822edf18a2d606c8de889b7cd12fb22966125c6a020c54a748290b0e16935c7206d659101c855e540e541a2e1ff3c6ba4bedf529305
private theorem goodA16 : regular A16 := by
  have value : product A15 blockA16 = A16 := by decide +kernel
  exact value ▸ verified sieve_sound blockA16 A15 goodA15 (by decide +kernel)

private def blockA17 : List (ℕ × ℕ) := [
  (2858749,2114700), (2860807,1835453), (2869103,2258569), (2879819,1043428), (2887067,1634101), (2890499,2418182),
  (2893279,2266521), (2896063,2116815), (2904989,235563), (2907869,1624454), (2912573,2875202), (2917307,2051016),
  (2918303,1140210), (2922527,2895940), (2942287,8219), (2944807,2721463), (2946227,337450), (2952283,2724257),
  (2954563,1053283), (2964397,1118672), (2965189,824154), (2997823,246640), (3006677,2798637), (3040727,1025440),
  (3052403,2582197), (3054299,2870857), (3061187,1276448), (3069107,2058357), (3069173,1042142), (3078947,948526),
  (3090067,1750327), (3092237,2590300), (3092279,1395478), (3096439,1928729), (3096719,2799381), (3096917,1345085),
  (3103679,2517562), (3104957,994182), (3106237,1891410), (3107509,1168719)]
private def A17 : ℕ := 0x6f9e3b3b7edbcaf96b8351eee66365df0604b405f3675bd7d7791abf495624b491bcbacfe1b012cb8788409f20c8b361e180d156bd893a167f253aa6f992bd81a53fe908182ce662b05032c445f46fdea8be70fb7f62e76a860550e52cb1d19e2f46a62f04e8a2a1bab141eb2b51ff2a27c23c10ca55563d9ccb1ad4fd907a02e0ec0811d4f0be8ad6bdb32f19bf7c24aaba6c5746f7927db0d273f6202a963bdbba7dfd33b9c84d8cbb0ec5dae4c0280c551bb4f33a1cf794b4d46ec67811b422cf911a885ba72ab25e617ed5eccc754a47e145accac3618bab65f419a4a4a43df2f3b955f16855c6d3fac97317b33be502ce888a8b0c174920e1599c5741f7b5de2ba81ff7999e2e43a9651ef4271dfe662de751490880d51c763330a50cc259e844d81c5bb9598a508efd1ae81660aa5da9e0ee7a11547330cec2ebfd94c395cb99a659b2d6c603c4b6a1e7dc73b70d4e2262d59abbd8d44f89048565023bb8f578d76a6593477574f5e5aac0dc2f3ce6d726a826bb5f42aa21ea9440a8f995cbcce9770245324bbecc8d31ea13cbb9cfc50e2c24f2650b2252b299e7ead772c6b2ee54976e2bb0487602540b12e2aece68ceaafb2aef5da213cdb29a2d967cf4d9e7093a4e7065e3a3aaaaf3f1ab6f64adb0407412c7946dfada75373d95bc8ad1f812b93c1d7192f038c1840621c76affec3d44fe1f88eb27df9466774a572d0787daf21d5bd570163fd07a5cf55ae23fd122d11d0613344481c35cb47d690e9c86466d62e195a88a582cead21684ec8762424befb335f7c329c6b86d118d8658856448a983b589b1be2c955d9b8fff6e5ce0a24486ca5ba6e75f112450c7803def8fdd7e9a8e1c749bcc2cb4351ef865dc0aa6558d78a450678ddac483125200f3b976ca878f03bf5b970d71926f78c92a59fae8ee21a479a94575719dd62eee8d11f6096d0b5ae553ca1cb8ef1237088f247f20ecfb8792bc7f99c74c88f8fc7cc64a3bdf498f457be5aaa7bff14aa7da825a81f8f03c051f47c290f7a11275cce3840839eba8b0ed9c3017d9b73fa9eb4b0a6e4a99f11cc5346f02ba6a0ab30ec457acc13f30cb81988fa8e8c76738e0bcddb4c9159eaee7eb2344703e596ba5043688c9b60918a4210878283d3ca651031f88650cc14bc23f139f838e253bd6d7046d371d2377df43b58b7aef4b6d487e28bd58d60c3658266b7421d31742425e12662a1ce4300dc66b9bccb856e3668b4d8f1ec23fddf77b8c596f6cac876a6544ce8461583f74ba49cb7cc7e379d2a9def478b544b98dc8fed1f2cd8a20b98461d1f9047d864ff5b11f21883d9abcc0fc1a540d991cc335a48fff64fbf4d16e18d84c9b02c84e77de9fc3fb23ef551f1404210872b08a221b567b2ef6ff946d78312098f327c6c801280bb5b059f637c8e8ca41f6a491e74d7f2018634847de69c82ab11b0f1c9ed9916017cc6e0943d848550e3ed9b89e5aab96da16533f8dbcd3f188c130e429fd7acc4cfaace0679e191bccde6ad98237116240a4a27f1af43b7eaf70f9c24322aae33af393ae358a6fa6c6131d6236e269409d678195cd2ea004a1d005d12fe9658fdbbb1c3d67009938f02035823dd115b504f124070deedfb66774fc51a0c29367dbfba68b8afa160b8e2efdc2f33b33a26c36efac1fd58a11426e60f44d89ce38f49c7a8f08f0df6f2b2a7c4ef6c1e8efa5fac2ade1108ca748a733fa0e8cbf03f09efce79dea2da589e50a519ba1990f479722a6029eb50fd205b0d06b1739a978fcdff3bc018988f59cd4297d0d05f4155a6404a8273a743bb1370de4df304c68ceb9fd802d4c7ffc69f4e11230126a2c69b06995c40bc83891f286887e0d04b4bbf1350764942dab643352fbd1e4241b99c87b4261b0d3d08ca67ca051d74a0395fdf6569d17030a05925ee7400eaf90664776ded2bf7e31a503318883224449ff81d927b2d64b74dfa974edf1e7ef980eb1abec469d6a2f5a4fa470e056361d1c505e4f7eaaa282614d542b2ae225514df2418587aeb8c645b3345c2f271bc97fd821881a9fecd4f007a2228cb1e80bba53199926e4924cc3fd6b479e94de41906c2ba70e041e5e7e4696499307cd93372bed2b7aef243071b30b3e0fb727c1f9a3578d54952cc9c36298077871b427a571edd5db164d296ca2554e29ee13d8e08419afa8e65a49c584463b3950483065ad2988931855aafaecd3a72b9223d16a4f3901863b258e348b9fff487745970270a539dccb40007e4a1e61eac818ff01c56faf3e5e1c14e33b1944b898bef313a8de126a481359ec86158607894e6f8c4a508e24e5f48586b9d56b8b22314d15c9d38da6dc9b
private theorem goodA17 : regular A17 := by
  have value : product A16 blockA17 = A17 := by decide +kernel
  exact value ▸ verified sieve_sound blockA17 A16 goodA16 (by decide +kernel)

private def blockA18 : List (ℕ × ℕ) := [
  (3112859,491239), (3120919,1609699), (3130087,2909719), (3130739,2776366), (3137723,432147), (3139607,2189818),
  (3148679,1298072), (3150677,2817530), (3154223,1145676), (3156277,1665850), (3156469,1177608), (3157927,1148176),
  (3166253,1984046), (3167597,2926348), (3170747,1149698), (3181837,1042140), (3183893,2603484), (3185279,172982),
  (3186709,845683), (3189083,2103490), (3190919,2447387), (3193789,3094293), (3194483,2817580), (3195323,1567611),
  (3203149,3078055), (3207517,1207283), (3211499,2335693), (3225413,2392), (3244067,492744), (3247973,1256689),
  (3254323,2831453), (3257509,2032036), (3275693,1649654), (3289259,1194909), (3300343,176763), (3302459,2757245),
  (3310063,2234305), (3339043,3244), (3346253,701511), (3350999,2255011)]
private def A18 : ℕ := 0x9d40e420deec5b62bbb2d4da622a2479d955edddc8870c0ed386ba7392d3970613e5291916007225126918ab70291ea8ea7d2c3af64387f83e53bb9930ed0df26d504316312e2d2d77901bc026e7c8f3651123926cdd555c4a0fa8231916379506a648fc7bb2d2cb506460187aa52f7dd3b9fa343fbc7c6f5a67cff750442f7952d99ce34ffbf41a22a20f350753bc87e438ce2e6bc89771538a96c92b542c639cd8408384a8347913b1989d523ab4a546a490db8fe91fa8171e9c59ce5351dd49e9430a3aa2953155c70ca7281086a15e2400dcedda335bc2b79847cc8ad86485709c4b7500817f639e2b37b97e9041ae91c9d4a7221ef7214421135b6d9dc339ff1a103c5fe5b1d82454d1181a5cd9bc9b0559d17bc569a67ea35c24003559ff170b692489a3e1c6f8e6c506b32dba6e9adadbe70279ce43675ec708bcd48fadd14086ae148dce704036a5a0f9d058d19a28f17364f05d4d32bfb0c3168ee0d995ec8ecf664198bab69644fd4a4ecbb60e0c36bcb46f215c9e5501bff75676bab037cc0d9575c928e8d770cf22be616891e4c1b1779f625262fb70f79d75019963964402f84df3441ff19d55c3c13b75c40fec0092da1eaa721b921bdd655b72565597b711f341ba06aec9b5bae36269162181a306aba21d2423106d9d0a2f11aae3994e0a80844d7415f8eedb92b6d4102479971adb50b4798f605382db3de79744fa1b229a7abd04ec8bf06396544723627c370c6f41f488ca8d4b0dccf40fa29167ebeba342c79f3931e22a265b870e0adc025dfbdd4842c47dfe571eac0de8f78c0a031e2a6b9071b913e8d5992abc06a534e36e93508ce7a1322bea72c5dcf57e4f5ca72de1d35ed21f1429e34c1043b7c655be47225c9e34dabdd0f32a0944755410b3ecb835368f512704446454a9a6c5847b74cff09547d03dde4c07a88efad00f12636b7c3511e18c8e7f34420d7158b162a35cd0a3b8c0861aef0062d2ce6139560a6b6eac3c33a48e62e793e2828b99dc1fc258e4bc2451a2675bb6143f10d575fb938d8d7efa8bdaac93ef7b671ec80e246a0562b30228cc0d566b9b2cd299f73609ec881cc8b80eb3168538595291ff9ddf877301d7c7781fd316be0852346f03ee9abb5ceff72c582a973cb19144a8a0a4bd70c34d975bd2c61f4af87c49fafdf73e16032879f8359bf6ad5927b6394a35002e493d0b9ca340498a2e8a8c220a144a0471c278f96cfe3321e8d9549fcf1ca2e11e49bf90719ceedd10794a96ae5ff79ab8cf6bac997a19c84284dedd6794d2a3701522f31c048b54f1d2ef46f97d7d658f11eb60279e1aada0301caa32ffb8986ed66179b0662aa4bac9d2d220c757156d88d9317d7980f69e2258ad5a1e3aa7a1e29189782673001b48dcddee13e369809d8347415f8fd6959ee6d8a1e87853238b104a7dea3d3035f765e9a76fc686b7941c878a6788ea4595b486e765f768a1add41e576b2fa2b9f518629db6809b0f1712fbdf858d6c8c4d8780d4d71698e93659215595f160e48e6c7de363541d4cd7ec622d288b9af91b6720a1c557e4e78dd19947d330bcc47c237c2f4e6f67f6592bef4edcab2fadffc7f42a4b34ebc1b8be350aa2ef4bc84138b8f5b98306eafa7a4191fe7f4284fcc80b6b22d3fdb7668ee7646a080eca81153794ec0aa2b3292d6bb6e49ce1220735ebc6a5a87bbea7b36a7d4b2cc7a8bd5178babc051b2b1b05bf18b72201c1194cf5178a0714bb025a92b07d566fa8ba3f492135fc0fe152d010f0df628cdef41a469c4ab9836ebeddc4c2c6ac335bcd0a68d69468a576b1275e87b389a8f8ee8b6d4ed55ccd1da1b35b85aef67716d717b572cd3203c186d6fa9919533fd95c77afa59bce51b49e2700e81aca03716479e79f320bdeaf11d27822c7a9668ed56212e0796277e2d31dbad65a7f575c5e96478c2855d93ad4d29efcab3264df54b92696e41dd273bbc312fcab6ef3d4e745a6fa44338704c82bc5a623cf16f8e289394a6beaca5d7320bcb58427591d9835cb467ce34f01a21defde99003a04331dcb63c8f14b733099297ce0abbde2a5676bf7e1a707460b12e890db076fc91401d00fc3c24e868e6c656343e0db2d217d9272cca2ae65da74949db6efec50e935e2871d459f5c1ee905f9f6b472dbade45b37aa1c2f8c152caf633a208c0f80071bbbacf0a49ef9e59765c6ff3401f3b03f6a4a40db914781e965c16a91cebf3eac58fce444066a4b417edc9403beb889a77990bb81690983d27fa34a5d60cc87fd68a88ba96181179ace3980911f99158e2308cdd2f43e17b8b0eaa66a3ed55d20f800cb686056832885d1a4a1ab55be4e9a6d07c4ee88b5a4909994d0937a7512e1a4e529c916979055aaf98c1ad9f1cf36ca6163dc8efec1cf0c06d0e6ef9ab462d9f34c63dadc8adadada9341a6dcf588dfb024ca4e3194c10fc6c364f9bd3c461381d858b66603b8f46a6845ff21db520cfa289a4ff5805bac0fe5bf
private theorem goodA18 : regular A18 := by
  have value : product A17 blockA18 = A18 := by decide +kernel
  exact value ▸ verified sieve_sound blockA18 A17 goodA17 (by decide +kernel)

private def blockA19 : List (ℕ × ℕ) := [
  (3356887,2108685), (3361333,1374954), (3361507,1258402), (3388477,2065175), (3402053,1335733), (3409999,1688395),
  (3415427,2397928), (3419287,1202247), (3430079,2685259), (3444323,2046665), (3445283,885702), (3449549,1672559),
  (3454307,259031), (3459373,2420863), (3481799,1622024), (3526087,3298405), (3531509,2859845), (3531677,649617),
  (3541739,1210559), (3547499,319481), (3572917,2486325), (3595733,1115424), (3599093,3121614), (3622739,358153),
  (3623803,1793513), (3641917,2381431), (3652783,3205166), (3655877,580930), (3657859,947491), (3662933,2055550),
  (3669277,2170736), (3682123,182770), (3684047,2054019), (3701213,531143), (3737579,703081), (3741349,927912),
  (3741523,996552), (3743717,2670533), (3784733,384585), (3847589,586935)]
private def A19 : ℕ := 0x3a57b341b2a33b546458e471fd29f9fd91bd32facf452938a9e63b0e587835754e617b030a6391080a62eefd8b911fa4be0d3d0de4c81b1e44cc8260318cdd9191aa72b98553b2be2f4ccceb55be764755bbda16a94d6cb05f22d71554ffb84ca4832800b4bc734931209c8bcd25415046ea1592d5230eac3ff9f6a1483af61d85ba8741a6f12c659ddf6ba18326150574c0d7ee511246bbcb9d2d161dd50c2942d882fb3bed51cc6f04d9b4c3fc82ba5dd0633732e2870efc72f7fd53c6d72e88bda74e6195413305001a1fb8876e3541b87a0e396a85e9ac088d5a7acab06bfb171513c0c343d19e62aefef651bcaa01b2ed93c0ddc79232970c27f3a888c4ae7379c247006d2279870b83cc6c1a740e7cf36216d54f4c4c2daa9e52dab874148d3faf3083d6b57e93d803a428e34af762a56fad9e325045fb2672d98282d4ccfae275d0fa22401348cf6e9b5f2e78d838c00ac04f30e46aacf2e3e8432f0f104c09152a29d60b32c36375bd22245df40d70796b6fbe39d17e8f05b3fa384ea9ff8191bcff2c2d8fb882426a9852cf79f745e5b4916896de0cda69943b17afb3a191d46fb9078dea1bed2b1b0b30339b41e197174015c34d97c893a70009d82f144f7e4c4e8e896c3959a839c3e0932e91083b19d2b36b0c3e74563be30910893e95e6a756d87d28ae2869e38969508d72e4de83e96251b19409bb872a6b6c3bd0d6e2faf169d2704b115906c2e2f69b18e0df90dd68c6acf66e6d1b76dcb1d2f6fb76e22c00d40d327eb5333cb757c734c349e6e234f067b4fb07e798d11ccdb31772d1d5ec2ee8ded3f6790e550c240f219818f5ba65bdb70d1b2b2f58190bb2ea406abd3dc2489d56f8b5e0609323dd54b8d9211cb34f3153e6060a4fc6fe6875b31d8cecbc1f6de6db853d53197fa24bfb55226619a623674b9ae4df54571b4cf095c01b78c242bf91ad37d758f031b8031232f9a019f593b9661dfb990329774bd84d00f4d0204a81227937461e7f13286a2e8c4d6d412c9f4b5f9687f777a80295d0a1ba888b2ed38e0af50cb258773103bb85f3511e6f62ebf9c07761989f08b36afc1ca745e504121308ae05e0625beeb3ab19c68730261e72b7255caf706391eff0b27b0da2f95948b927311455cbec0575515ff59baabf2d8760e02f6c41c1bafc271b32a1b15739b90fb3031124acd108324a71b605b95b0c19ba11fd530e43f3a2b7d7f3384b8c0f3d697339101ca60aafe32d4eaa285b1e532973344ab9a8ed25350c9d7c037834af95cf83c606630db43102af2c13b6fc95624b278cd3e1ec8b309e5b3ae733607cef2f49b8863f240e62943e6c1d6c287c6c3d3ff07e1aff5f19c6005b3d0a68860b180f87fbb7500e337667a8128ce2da4ea1e2df496ab1e21057e61026e026f6ef6d74c88698f0cbf0be17f09b34baa068eb58030aa2f03b88c47000e8f5cdfecb01bf7b2a151b62694f8e88bdbf4d880d86ade5dc78ed976cb8897a1cbee88374258d52eee40f42ff7d834af56b71a3b9e1b41bed1ddfb29b45f8355eac00817e124da3927540231394d0aa1ca5a635d95d74d1a990891277e26b98777ddb97f1d6f7b49dbc07a593657dcc1708e9ff2dc0e4b49bdd3abbb3e5a4674a8e3a59bee24542a8b62716d69e1039394dc092c4a65ad3a1a9d6751c65db645449309ca87e86ef47e31ac4abbf011747f3e73c43cd3b5c3d3a46bd60c753360ad2aa75f40c19386c666f212cc8b7d318a0ca049a9c6ab1093c2deea1252f1c0cedd02975f488535cda729c0551933109877f282e2c96606187cbb63f497399cc75dee8e88362d88a9cf86990bcc4dc75306cb03f36209107ba1517af9a84304436e61b4079176a01c6861658ffaa5fe85f9ab630fd93f1bbe0ed067468c35f84cf715d120f0f60660f9a8982c9d53c3763e8207524746ebe193181c954e6e3795aeddb3cbdb2077a42220f8f8dc72fc3b3d6266e7e38bb177b86f1b532dd2a880527b08e8bd951d2638fae24a7621a44743bde75037907d082f05f83907c584cd675af68b59713f179ba9bdb0f171895dabb781189befe1c0f8c3770d780c8592b45c5dc02efd46b227b50836617b964c3cdb36610ad1bd8d45f8b7951d1319c56e3c96965826c1a0e9cb19c356e33d97837fd192060514f9722abe918f1649016fdf66a88a2d937029ecba8adfea7d2c321d5c65285a1da2d7fc003b504ee87b93de7adebfb78303cbb9933116c442629b6c2ba289a63ff4982d911653f2b6339fd43c4141184afed787904b1dacb951c6373c1e947bb7bb89787e43e87ede8b2084c378b62bcde08f9b25f1606ff07421d00f9505985133c9fd479cac990ba83e09bba76725b7de94e71b5d9e76246c5cc1983559c96318beaf0660225faa7873f35c4f63e04b817543b95e629401b81b3a1a073da1cc1dfefb93fb4e914bf3dc17241b1e660d54d71584b6344b82d3ad355d211f34f423b258e2fbcb7032f839dd7e4f56180e57bd38618522de0700fca94c06c2b51e4f970e0aa21118d6f871fc11295ceaff2ca48b0a6492a4c7116fbd7fc62811b14dc2d621e9f4a5f743da0cc096d4fb70f232d4e74ec8e092b6fcac0d1cbab443b05ac550e72d676a0c08f003d6b86f75b87e7b4e57e9cd6331d2dd9f1
private theorem goodA19 : regular A19 := by
  have value : product A18 blockA19 = A19 := by decide +kernel
  exact value ▸ verified sieve_sound blockA19 A18 goodA18 (by decide +kernel)

private def blockA20 : List (ℕ × ℕ) := [
  (3856147,1886782), (3857803,2172311), (3894307,1941409), (3897683,162289), (3906709,433589), (3911263,2647206),
  (3934967,3426996), (3937757,3447148), (3939443,1106856), (3939469,3007433), (3939899,385218), (3940837,3717829),
  (3944389,1429075), (3956647,775426), (3981973,194378), (3996077,461434), (4002797,3551603), (4015829,404646),
  (4022867,3497041), (4029667,1990184), (4040723,2805588), (4042543,722072), (4095629,3389727), (4098613,585637),
  (4144043,1920490), (4157773,524246), (4167413,256457), (4168403,2705122), (4168667,2438481), (4169293,1307658),
  (4170773,1349261), (4172573,1446073), (4193869,1150023), (4207309,1689663), (4210109,1540943), (4213483,1764052),
  (4214237,3255508), (4214939,2420776), (4220653,2100099), (4229503,132586)]
private def A20 : ℕ := 0xedd81962e96855dd765c3fa29142d56d453963728a6f3ff7c4203bc56bf9f67eba1ca6c760f16d2d898553ed2351db207d07a16edff3f2bf3b797cbf726503e3d0269dfe06ff07201966772005363c9c396e3f145b6bf266ec95911a980181baef9e603411ce3bff0445e416551036a5b5d7da8bb885e1a98189e71596a476cc2123e585e652a78d72550dcc597829ca91f44a7e32041a83dbec455b56b6c57669500e13bdc8d807f7ab9ee35f52106fa9edad9a6c6a42bd526aaa509aff8fbb747b98461c7c1e5b60d4ebdba4c66e8a799e7985b1ff83ee7d8280a7eb0a0e573f5cc0e74f6b58034e20d67ef83ff904e86d88432e0d657264a6e6c162ae825d84cefd690c608ecf0ccbedff466265ad7821f2b9fbced79a28a52ce627657b77aab2cb087e88da598b2d5e04cbc8cf8647c78280e9c2f4cd139808a428bf694d2b6c51ab969bb321772c8db363b79f0b46da9f79a2c03ab8df400d34b6033db1fb7cf78f6facae586ab7fddbc51573d697c3b309f1979e84098d6b7c9140b4301f2beb2ef37e749415cb4ebb0ff7d85b6c6fa8f798cd768902e98b91bbcdd90daf2b309fd8e298f845dfa205af4201d04bf01b3f9be99a54aa67fa20658f4b4836cafdf0d0e853d1d5e3eba8502e8de446727a9ff36c4cf06459d484649f8dbcd32a675000677321a86c92ad2bd14a9a1cb88f991d97d00241d6a1589dff167d518591253f97f2a0c01ceb5b4ba03d92d8756c82e7b569aa2e28fd49c111319721718ef71df1d6f9ea8130e4cba2cbc9b28dba44e4727c1c5b8251fd8af757c4f176d77f7fab4852d151f5374b50c36ba4b6c153b58158cb3241e855739c5764e5b1b7e77973f10ad8298c64eecfa33235b2b3407517e1fd801cafafb0e1d09b52940b882ea1c1e482f8c31b54e9b5212e992ab36323e74a0227779bc673bef520864547edece32b2c8f0493d9c1a86b6966682384cb5c2c724ae4f45d92491f8871eca88c1fb7600d628ad74af75e34cd38afd4da465819a140f13bea921f1206b8050205ab6a2d6f6a78b13d09bd1f6d3c0af985693618a16e02f765ccfba2aeaa0bf810caaf762253966b74e76258336e00e50a111fe23953b1491d4c25d7ae712ba0a7e21c490839c6d50ce36cbe2125c2d46506465680a88156e985f2e72c516a68ab55fe0f75d45eb20f1c24f174595d3f7dbf74dc10db62742c96fbc6e9f75e89b2d82933f0fd78c3199503f42968f4542b0b7aaf03e00d12b468a5d65bb00facc837ff8b949cef1c9aebb641c63bb5f392b94d4d1d117fb4cbcd6abb8bd68b000682a20bc58b9cdef34b220d42d0e997b438224d64e6505f2874904e6eb33656b783cdca36504776610aedd1c643fc04851f4f26e53a923e542f951b7c9cbf4bf5ecc380634053f9a00c830a0649729bb87e10ac27a36922bb92a96175b1348e778b765053e647527f91618a5f43aacfd9f379bdc7472af6b86404632e4f73888c9f74da7ce8ed7511e2ec03a895a3a4844b2379feb2250a8f7d780bdb8e1426ae50f8faf2655b754b36215f65bbc2f858a13d9cec552552c9a3bd7ff0b7e91df03a7d7235f6593497c5d96cc576bb9a958c968f57ef8dc23bbfd6d52667124b5aab2002a8911083d5d480211bc6ff81bedc97a4f0e487311a0d5da7c94066d526895e9c16f5f2b9b49d75378447f749881db3dd46dfbb4a69fa479ed70407518cce6402780e904e604a614f1e2007dd5fc40b2b530e7d31e8c060dc16352994d2ca35fb741daaaa2d30778d5a42863dadd37bc6d64877f84c9f5229a5692ab99ed4dc80b195be56f443b997a7735baefb65e276210059430382f0d7782cda21f9f7cd6b89b2d014333e10e2250e1b336ac33ddd0b436f7247c8252d3691036fdf5fe7c1a68e3fe36ebeab1c24e66b3f23e56828c96d4880120d0ad26dcd626a72000a75d2bac86420be84170620378f755e20c78e8d7aa072242ccca4c36a5c985ce9eb5292884ab19a714224c67e4b93932a2d044e9506bcf067430ec39be92b41c2fc727417f00306c2fc0d3784e7052b3a4bef3e16cc88060544bfad9bd62c793aa7dd43b8cabdaa3e20a2280a937cbd718cf1ac675dffcd45ee08ba475f305f518895b5dcc469653b429c5f251438466fc706b25df3e91c6d3b54b75bdf62a670f8cefbec25d1bfbe75dba45b11e9200e8f0e459edd9499a05ceb2a4ab9c562884cd481a595bff5455fb4b0c51c3d5f57c4e08a6491afd0aa20ec16eefb5df9b9cbc3f793edad18b3758e81ac521cb7260b1d3549c1032ab9bb68fc0705725d7e15636f49bad4c807108e06ea6248cd9896d5a4d3cbb8b6f6de41100a0047514bddd0d19f26833567d995ecda4cec64a1c22035fd00a483dc0afe860bca8084befe2e4efb0eaf08bad71a64376a69b48f100592f364258014979fd094da7970a4d355ec20ab39e2f9755178d89507a93f88a61a46adc173d4f88314877f848af2af047d4106da5b837d5ad05c451d0c422c1d0f11d858d5349d3d81984b9f27b2cfe98437976a1cf8ee0d0be1fb1e43dda0b3ff8328f12e750bc7df8cf890ddcd30188afc2344990661534efcf6fcc9b33bbbbc1b3879c62ee48452544e8e106333f15bde8a46d46ef8117f28892dc0482d5f2a3cf589bc9f5bdd344516b81a12b68b861f4a252ed67adb11eca75938f4efdf0c3f2921033c3aa2c4bcb68ad744fe32ed556b7fe45080fff063c9cadb43b473a268027e28dcd27e7028ec3db2b49df2be00642501ee4687f962363205af2a0f9c7344c4bf0ba09b127ac02d5f0f7c00c84eba6938b
private theorem goodA20 : regular A20 := by
  have value : product A19 blockA20 = A20 := by decide +kernel
  exact value ▸ verified sieve_sound blockA20 A19 goodA19 (by decide +kernel)

private def blockA21 : List (ℕ × ℕ) := [
  (4237117,1833516), (4252583,1521930), (4252877,422268), (4261597,3931866), (4264157,577830), (4268213,2333944),
  (4276429,2313037), (4286549,1632130), (4290037,3321713), (4293637,2342666), (4307483,3087505), (4336027,3195596),
  (4343519,3843384), (4345469,2561527), (4362223,2477708), (4363523,1398983), (4390663,822189), (4393853,1005289),
  (4394023,3740188), (4394063,24161), (4413419,1657079), (4419907,1539336), (4450517,995696), (4455029,1177931),
  (4457623,3437721), (4461439,2189150), (4469723,479690), (4509053,2897230), (4518463,2867502), (4562539,308409),
  (4563133,2312038), (4564933,69234), (4567637,2516227), (4572247,406350), (4576279,3887081), (4581287,4240504),
  (4592117,2430713), (4592429,2013460), (4594189,2668256), (4595879,4167201)]
private def A21 : ℕ := 0x780f239fbc1e8dc4ab55d2821586af24a7ea2c182da47beaada70215c8951ab16235efd3db6afce851f402a08e8566e7ca4fd2f4180f4c4a9635870c635d176d55c951cf4275d415f4665d018353ff6a6d2b1d3db88fd636dafbe5f4f5da7f6224b610c689fc9d7400fea3e67b1a7956d0f5235d76a65eec5b84b91542678b56c28cad45d064d48e4d7b9f9529bce540f35a91f1bedde9fc6124ce40d01a3f68c0424d2095c96b7ff5b6120b3996acfdd3ca1af945d38e57a3287925ba6e53aa44fbee4ca34f5fd57e2d2d2ae1411a5b0eab012dbeb45b1d4b8a46806fc1250ad55e2533ca109c0b37cd10748df73f0e49e87b77f9718dcb1dfe1bae317752d0c56632f0c853ef13ec2584309de00e15459555a73146304e81565860e055613d171b1f20dd57abb09d2762fbd32b0d25993239c3d88515ee6b03eb0205f4326b9f30e1984f7ab5347420594a3ae09fb284905cd35d452f30c3a5ef353cecbfae5f2a43cee431f7ba6e83f8b39d8d1c185789d1c4e65c6dca9eb3c94104761f2f92d09183f6d285fff9199770790b7a83738e825db3b9a27decd95421d84d653871517afb5241dfecaca46b40caeffb048082ceb307ba4b865e468367597157dba76d7f7bbf72825a4c08185bf680f993dffdf7d065832b3a37a3f12239c93b50cd2012ca4b4fc2c1be06b6001e66bfa14e7797f565c323c8222e39e767a58898d578f6a3da215a98b2a4c4e0b0ba6162445af345296daa07d55484ed1ea91a2179af1efdf8e13b2136d0b1f10828d30e30c7be85a37eecf660d7ad3432e080d2dfe48b9b53fff86affbf32ccdfa19c8dfdbfe7e601b8561df3dfd972ae30292c67484147c64fb6859eb9baf93ccfd8f2d35aeab4683c08e2e45f2dba457453279b7651db7e50b238f11622131d1671206d626141f62143aa263de97b4bcf5c0c724845753ab0578a5ab4eae720d92994f97c910733ea8c94289cd5b8734feb15d277ec1ad520ba7ee98c78c539896648b0e332363984d7faf4ae5e6b0ae41ec6dcd6cb2890cc8a6f3a38365e422fd8eb19bfd0b1f6f9624195f14cf1483db85ad217a9829d9aaf63f7fe88d6518f74d01426089fcd2d40e8fa334cbe37862d2b3271162033650271fa2ad50c80da77c51481015e556fa7fe7221a684963cc4cb4bda68d7d311f3a92f27d0b47ea58fc184cc5d405d34daf7527a6a9fcfcf612d7a7492e3d749df5b202a787d007477a3f1a5c471247a8b9ef5ade27453a58748549705ccf7e92de9c2bf4616512d4170f0e14a16c97497ec373ca2c56498fca4faaa5e9ba1a836fdf14bfad917751a25446bb84614f4ce6109b97fd8c6bf7ed3a0a4fc425c3175976bb9f80fea96d395580515f386589fadd330468af764510054255cf595dc2b13b9f5b738d17cdfc76588000f68d2291e0972b9f5dad8dbc2090ff3f45812aea1df91606f8f1029d26e02e597ad529dcb360dbb1f061511a91b4e7485d5cc77e11b51e9ee22f035c161a898fa4d607a1f92701b9e70dfc5c0935a97e8ce10f97a33ef32d905a4ca9626376bf340ce660b14e79026545e739a2fdfe4944937bb0e6b9919cf62c40e700a0383afbab7f4357e04c80b590831fcfc3f0c29144beb28b176861461784d0d57ed8be65712b21bbdf00942220d0e5b9f4cb5c36678529f02995e6b73e92542a321c8350c3700fccee048d88d9c80f92704b0441322c7530f8a4782c2a645603ae11433612de1cf11afdf151a31406cac814a69e113a0bea0ce753ed3f89b363d06ea1ead971df640ab41c712c64e681bf49133892c0bea0442989e4c206cf85334c947ad8600510e78efea7bb1b03aa255ca6f1348c9be8cc48bd88316580c56121651a1cbea7d3461cb8baf802c43b376df69d47c0cec9776fea006784e5675890c76f190aaef6006be279eb1f5b1d9d4d27c87accda2eb61ef3fea9b5e46ba2fc68363e1ada831a10ca39d9b3f6212b22097f1e88dbce2a33084a4c55454a2f1ed1527b395ca8cd5579689190713ab87048db79a034904096e12eaa48850dab9c94eb802bd8e0b7add2d86fb731c2bec009ecc5a6e042db667cf6e8f8c2a406a8c4db0abb4301280641ff415fcc744c82f4cf2d38517a9ee2e2e26590e0d0ca061d90df7f27f9c55a04184be4d1a830c43d7be1321ce51afab03c9c4cf5c2785cd6037d7536d92e53214bf424346657e5f376db0b78fa1e7d771ed469a6725181261f139408d02b96f0eebb0e46fd80b22c8d4b6747789a1fe8173c7d49f0970e974f86d81327fd6945607c9e32d786c27aa4c52ee142bb18f16c34a48b8cceb7351e5a81d2bc3c370a70b492b3aac5054126a76c3db80308197921980700b6c2d6bdf2d4a229d60a7363dd109784683820a7b5204b0c0d711f9c8f7b1241781719aca3608e6f0c0f0f0418580555cbc8600ad9084c08190fc5546de2a37ec0b74b7aff67a8eb1398d0604e510b38ade90a98e4e39f978c6caf149650c8de2a759af7057fb6466037c6424fcff39349575b64f66dd29276a117dd81fd71f2e4723d7546c5ce14041251e2c9ae6f01011a3982593c05abbaf70913bdadb9ee37de3cdff111a2ff36b75c2f9c5af317d48ba7ee67f10e343ca7e2c44e5851fb71ae3e6c4d654664de8eb2d181222f6b5b6122a7d5218d8009b06b76b20025e44b01af26b0eb896ab88dfa6dcbc7a39f411b47f63ad40a31d4a333238e84579a0e25bec2043aa20da9c4d7f24445cd2aff39154bc33d6e36cd7f698a8eafe5af82db7c2328c7a443296501b4e47f0eafef1e6a6b0fa908e8c70bac251ce1e07ddfa416fedd7709ab6aec52cf95b97067597c019ab18307afb823394d4c14dbfdd86d3797e9b506404c7759ebc1e9cee354f39d03a5a6563adb5a95afa6222a4d2c1811059b30445f0120866ff265db3d7cc274c29520d50a8c1edadb83b25718eae5ec4ed26c088d91d42dbc7
private theorem goodA21 : regular A21 := by
  have value : product A20 blockA21 = A21 := by decide +kernel
  exact value ▸ verified sieve_sound blockA21 A20 goodA20 (by decide +kernel)

private def blockA22 : List (ℕ × ℕ) := [
  (4596047,4382742), (4598933,1657104), (4603759,3591493), (4606079,550690), (4607467,1050493), (4611059,4118587),
  (4611083,1508799), (4620919,1071897), (4631863,3002378), (4634023,434536), (4638397,1426365), (4647527,2619113),
  (4648487,880275), (4668637,1146751), (4672039,3036946), (4675147,177640), (4682443,3656036), (4709659,4117283),
  (4748749,672785), (4760003,869102), (4772227,1280237), (4775839,137614), (4775863,3233026), (4778663,2265926),
  (4778723,2150316), (4801603,841308), (4805539,4170925), (4836539,1045328), (4839899,1270886), (4863083,3024118),
  (4866559,1525811), (4871959,29052), (4885843,1437721), (4887899,1519248), (4892579,565128), (4910767,870479),
  (4911943,1559038), (4913539,1450759), (4915847,1424683), (4918997,4182158)]
private def A22 : ℕ := 0x42e71586fbbc10f72dec9cd999443b9fabae16cb397af10cc6b50d84d2130a7db5216d913ce0decf89152d134aa8e834cd2e2051e196429d89531aca6ad34c3617e31ef321f56ffda7d50aba5ecff084ba34074e0883935a90b92e3013957b3953fb19f832cb23b0f319b47c02eb47c1862ad2982f522820271304376f90fab9097a5addf57622b4cdde69849af7e96287b8aa363f33220fb5df9422ca9762dea77f60c5e8ad7cba8d1010d67980d34a319aad31492bff463218729b1b2c43b2250cfcbd18126abe22b583281da61f7d0726db59398d24a366a920caf86a5a2596006ffc3b6f822cefda76a4657f819b3bcd164b4adf4cddcc876729dcedf2e497f4b151f85b223f1e663d86679686346367f664d5362de8a96c506eee95369be50eda119a6717edc3629da1b77e46902154b61cece327e0bd18b4cc9513a985d02831b8e5eeb200cedc13398c0ca64e4feec9d9e23ff7d1bae954e147411454c84f31dc9340c40ab6de21c2fe37837bed22945554f028f8537e1e5bb505c1320d064351d9bbb65781fbf229791e3a5eba2f3c55b14a72e09e2fa3d5a2ba6be31d8c281d0157a216af5ae13ddc903bdc29794f63bcf4f6cc44a281a0a63087810a327f5eab9b0e145ac42541792418dae9fa39c837e16073508ebb211c6329b46e62e71edf3b140671bb47ad95e272004d1b43c397a0b619a0af4dd49726cfe118920e039a28f358be1c5a1be0b19db8a2cbd7bdb368d0926c9059da2b2a6a5f81b8862e5fddfa44c0b13f110c7d547c093a487cea6b294f3aba293a913ec42150a86b30abf148ad4604b9373b1269f965c38463121f5f7ec2e1f66e6d0d4de8fbe801c6423d6ebf1a64d9bd1ad45582ca462a3d981193056c8552de4d09d032c6d00fa492356d548bf9bf4e5e4b8364bc43049ed8ff301f1c0d22e33d5ac599d75edfa206e8be11d66a8e125134496a618fd179ffe462134091fafaa6c4f9c1f81ee0035516d827c9798f4208e5ac7f0713e6de6549538708d3aecb720aefcbd254c9a15d616facfa791270f9d62facf4ff6a43f38611c56c1198bab41f80a404de338dc793b0b45fba00572c916c39ce18735cba85d1a0c0ea13ab9506d17a16bdf41e166699ba12f9b990be3c1d23102bc11b7593590640af07502f23dc301c3e132c50007a13dca5e5379f1e7a88dcae784c7561016a20475ede020faa5058e60e5ec2d37375553c0b5cc46cea088097815ba92b6bbd8c28285f62e1a567064f83aaad75b205634a5b018a2280564ade0b4833be6c8fe588b669e860b8effdfa75a227a6d91cc60b97309e3bde6ecfa1c33bab04029a9ca2b3e58e43de0dcff563a203901e0f37c942ab6aabf8a06c81742d96011b86a7b2355d4269de55112b5d1f37b378bda909329de9418cf8171a8b8d7d784ad8fba5ee0b4daf6c79c29e7bc26afafd88311e6cadc4617db4451564169d790c333465d7650399006316da1bd13606541f9d4238955f9f036a33ef6bbf16c0ae1f3040c084ce83bfdd045855f866c0f107d10e68b12adda878c8067aba07f1f10b1d600927d5cb234a5c43ada1440e49ed0e849ffbdef6fe72eeb9270d88da4d135a3cf0fbe722bd0e0de94f572706a3b7b9b873297d7e0c60a192c149d6802c39ff32fa69f3fbc1a08e06435a9475a9425866dec459479a512b07ac1096670f4828f39c4188bbd5fba0d2839c9e2a1bcfe25bad5296678f93bac82b98690aa75fa8da930308eb4bdb73142caec26a5852ac37692d69e9a471f666f69d72913ab55b6ab849758198ee93d729e24d5fec8a77394b39f022593f8e9c0157a53ff7e86b2cb2c5392613ced8d3c315995755d72cec4d15194aff7d1726df5bae27a7ec5570ace793ce0a250f03eecb1e07a1ec08a75a309b5fb5eb5f014a021f6a79277c1ed54019509ed56202ed0fa5fa33178e76365b3baeb15c2a64c1ecd10aa28885d700d3b285e3ae48f61dd62ca0df09c54fd04785d8ef31ef32b0c1f650226075508046905c545b500e88d7342e26ba78c798d1de5c41a7df8d0bb84353370667fb60d3b214499bbc21b860e45c08dd31baf88dab7ca08e7e177f3523e6958b0a11c4795b06bd2e82180c632ce084f5f59bac801ed60bb7b2aff89bd9ebe9b0a0ae505747877c0d3df0870847d3543b4b3c1bde033df2585d5d39899f6600f4b1d5fe41164e0df908bc3d614d0be044aed6e73bf00b978c918f6bd20cfa88ed213527ad8c46e3d4a60c19a6e74cb3c354dc8b35144d7e9a3308f0a9514c018c6643aedc18a850ece7e591ad49b6a04de4a0e5a547ce6fb9931d90a16074b969d7a26dbd8272b885ca86546386f44690d9b8f9f6a80eb71e93c2b8010096121a10c28d6efd4a1349e0dcef426e2860f59e67020d6e5530d629eb93f03b209b8a017597d7a74d443a654ca8506017ebac662df3e62caaa43d582a204d571b6d13e2d359da88b4a8927d135f36052608673cd3a743bdcbe0c4c5a9b59dea3ab8ad98850428a813682a7ef46ac8764abc6f0c4529780391fee7328819ab263cda19208b2bf3d8e07b829eda51979e3ca53aeeb16b920c6fdf2d0a62899dd9783cfc410e7120dc6d5f4c62f06ece21717b2685022a3068d91946f50357063feaacac25d447c1a3e486ba95a7e944c7f6f8dba879cc0db507792c145b8ab1b46933e4afe0e9ee2b54212502d56fc805900883676b4781d633f8d23ef3ff0d404a200806934397789544fdfa9b5a36dac985c86382fc8a1342cc3b77641e782e64041f55c49588a8aa7926ce24635669da50069813eaa6c783b01bcc7d291e448001478bce6e031a87da7a7abf3329b321e406b1ca20ceafdd6800c89d96d886c8f3650f4950d22f633f5bf4abf16a027afe203d3a61da62f8d9abd5a8ca5b2422b6b8f4c16850640a8f1a5a26976f6901e74c43775d6618facf634f11a3e7c705294c7a9614ea3f9bc5839e68c6014c17e75db9e600389dba2f3cfbaf571ea5a6f649c85b58b240097629b8b9a9de0a99c116f88e5957309d8dfc94adc1101682462e9c4d6e0581565643c54da95bd87c2aa44f2daa13b16c56ad0053980ce1f49e3370fe3c8a37901fd91e9201c517c5d5b811cd80dd
private theorem goodA22 : regular A22 := by
  have value : product A21 blockA22 = A22 := by decide +kernel
  exact value ▸ verified sieve_sound blockA22 A21 goodA21 (by decide +kernel)

private def blockA23 : List (ℕ × ℕ) := [
  (4925399,4150498), (4944733,2593190), (4953679,889524), (4958693,3974110), (4974803,3444168), (4976843,4387832),
  (4977443,4166106), (4977493,3205288), (4978079,1235282), (4979563,1428227), (4987399,1971207), (5003597,2038101),
  (5004679,3068800), (5012867,77539), (5013527,2417119), (5024293,845170), (5034707,2506921), (5042437,957128),
  (5057989,4306071), (5059213,4457098), (5071669,5042537), (5073763,1695477), (5074189,1985316), (5074709,4747887),
  (5086327,1175243), (5123623,3274166), (5142733,2896374), (5159239,4052922), (5178067,1766918), (5210999,424208),
  (5237923,3709422), (5246179,2535986), (5301053,2789991), (5312479,5003373), (5324989,4398083), (5325109,3289988),
  (5332157,2969772), (5345903,3240039), (5353637,5225430), (5424763,1703849)]
private def A23 : ℕ := 0x2a688267e736c0f3b4d46c60089bf374f264753f6c91939221529be717e46e5ab03d3bd7d9c96f3f50b365babedf256c2d22c730d70270b2e296f533a318a6e8a7caba2612ef2f2168256b397eafeb6ee3c575f838b80e064bfa9332c07e9e19c0d67c66a0454cb3a93f2d7f657605627ea38ad4cb70a2d588587c557f902f6bc2a65d4f6e1c081fa6bfb76de7cdfeb5f8a3c1d8fc8a33a5d97fb4eb1c1268ead6ee0c6ac65d7257a6059c43192fc5019d741827938a4e2451c7d293c4f4aa32c158a07d3c3eb4781b9f366781bcdc84efdd73009f065278bc7ed4d7822ea444b518842455ec8b6d38a26cfb67bb684c98d5181b0e0665688ffbeac84f9144969a1cc23facbc8661c59ee5865349a5b9aed0bcac97aea99839b6234b9291b436e81758aa04553e6346bb8f5f48b6c4953b8b425690824e0cc1bdec6119da140529641eac644ec2999f741f80aa8d803d2587143b4940e2d59874c43b0748d72e963cc4f49498b419df3b9663c97a8a5c380fbfe643c7d22b17a466d0fc2b0fb5d3d98cdc29abb3dfec6847bcfcd14cc05f5d7148dd7bdfb7b14f18b6db473f9c6dec5943f22d225c1e446b81ecc33bee405da0d12f8792a53568e762f879a6bad20f5788206cb6283e18ccd45e1820d8f1a360f1b3d4eb2490b27a080b24dbf90047add6984053d4f935e9a722408fa6eb5ddf422d17783118aabf70b2a05b55f75b954f734ef371971361916cd1543aa324e7104ea7d1b54131bd3d0fab8074e954780bfddc6328b2c5c2b094cf006e22e228733083faffc995f6cfcc0768c897913b39447bf13b96b14dda48ce1a0111f567303509af9e97ff714216f959c91760d7d965e7fc3700404ff423cddfbd8de5d8de824cbe3d03e3e72a1e67d96ed7f67ab6f9586e1eae0184982c084f30d1e1163dbac3ca97ae6aa6b6e3e529a718a7ca4a0343c6b54ff84228d700bacb54e2e870c9f2aa6aeed0156a378bc2987ac7310f4a49653242e1455c5592ba9a252167910f446adc5eb3e37b61c9274846059d24494573fbaf77d17bdf9d59356f2ff3429dcfede8f2dddba79d1c313baaf6a8435c05d5834aa27c138a6b6652e55ee893e61fbe41d0fb6f07639fd945f9cea717030221c73f3b186aa34423a11a62a855faa6a1153a82600ff21e7350c23f17b2b546517bb6acacc11879f531d6f38b0b665eb90b65da0a7f62e55a7aa0f1e6962985244ac7d3fd634002dac7bf73aada1c806aa3bd606dd18f27bcf421418b03c339a8039d67b2915383e1ab474edd08ce5e5c2c766d6865f91f992ab18218605e8c64549b7af24be0ae36b053061cf8ebe086743bed0245c28711f9c0148db583a900058a936ad0c807be33cfc920b2c0b5d865261bea62a12ed10c16f5bbd098ca335a181e80c6726211177569ee5256ed03e498964f7397e28219c37f24397533279b42d06e8dc1ee359425d551de262277bd0f62473c95563e5cbc2e246b95b6c3ed04d9ed39717bd968420f6c2fdef313d27e48aeb13dffa54b5e6a4b455d2e4e0004a1234321bf1ac9c93513c61181bc59aa440effc178a9be251e8dacc7033971f49361a421ae9e40ccacbf7ae4ffaead2f281a862e4fc3c31f7f4cc587d8aa21190cac52f722718fa13811d9001d6c45eb4ee8a8e1a9e63b427b719980654302ce8159c7fbb03e5a1a048d77efe5dc9c0154587f5e260595674f91362a9dd90f8b754072c0a584c140fb9e052728569c0e693cf5d50d928c893494d7875d9e4dd48ff8c11bf543d881a85623c5caa59c32cffdbae6cf3340f3defa4f969c5da502b87f97b7739c9166676482fd571192ca3a437af7f095598796a87b0a5b12bc49dadd55c7fff8d1e38d3172aacacede467360e9e1498b282a1df4ea156a0d58c23d564adcba4424e437c9414b5fe56cd7bc8fd20f0006f3f1e92b19aa39964b10c23c00917e36ba38282bccc0dbfb036a39544b4ba7df9ad292d7b872aa7a8fb4f8f345bfd701962400e506a8b9a748e985d1c8f1e5473d68ea9f73ede1dd4dfc719ed766844745d0457e6a61347a272874ba0565ed8fdc4cdbcef248432696790e8d03ed5f1672717f0f8e818f5b76be1214dcf5028fd25d5e4e46d2328580b3bfe3380b51110198b0382cfd374703509c2d1787de167cc8ef1398e21d292798e878be19eefad1dff283ca1699de1cbfcfd77c0528fbeee102a623102c7a6cc31bc30547c641487f887454d91b4661595d2f5e1f0aaa895e6921ffaeee6145ad561716961fad626b722b8ed5c16cb006af8dc246333fe96f0e9295b86d12b612ee4a2691b65cc444fefaa4624e9517258a76e6cfa4301c74f95a924aa713265e139d3995441b54c75028d02731b21ac80467879d36396dd4829ff285d9f3a1ea829782cc5a16d7f233dbcfc09097edb4792345f3fd6f39c8449c129154cb6a86809c6b29c78ed695baa1901a76b8d05986b3be0ee065108f0ce707980bc3e9fc618ab2bde00f7f5df16f67098cae49ab19f41599fe41606290a79e3781582e7d22b28165fe6c32399ec11950e1ea40ccb9a5215f9947a382bad053e7b2ee3517f7111047ac23f60677d3c584290589244da60a2560d2c0ffc5bc9c2ff474410a789f4a878c2ec00dee9cb0e4c82c75554e2f82b1eded483cc7faf89427346f9502e53d745943cfd1b5e42782e67c1c3ed402de61725f1195bd36bb233da4cd0449e88f355020ab0264536f81b218c6bf7a51195c52152a9a900528de1f8281101914d4f9c01442c5a1f323e49e414fc4e6148280d68d2ea3f2a462fec9b86e93c56801610354f91f112d7aebae0626651d09592af9bb13576e2b837d1b062153aea758bc9f97ba8629232f01925ebbe80d4d98bb6f9f2aa84914460d16afee7acf6123120217435bedb8f30a449fcbe150596bfdbf7c2c86667c640784601841162b169cf175a1d027cfa4c106c4ade38d4c56afdbcf1012718d4850bc70a82f36326b7a64c9a236f88d86c2c85a88f44f235fa9bb52bf651ce64b88d7d3b5472155167408fe71b6f4a12a1e1bd83a3bb1ee8d2bc2020ef3b77ff0e0a586057981000730caeb3a013125234a6958961bd02ccde88e019439a748adddc3fbe281cd1046c89e26af227591c06f7df4fe9e1f162974dd0963093b09abee0e62f7775ee98447180158aab498d2cf0401f682480b191a09db160ccbc83e869776e8bc3459b5e14649bf6e8393f6bbd51e7c03cae603fb5dbe6aedf7d5a6e8f22e1f4d82244eb22a9ed3c30b20d0b5d842cc409c423
private theorem goodA23 : regular A23 := by
  have value : product A22 blockA23 = A23 := by decide +kernel
  exact value ▸ verified sieve_sound blockA23 A22 goodA22 (by decide +kernel)

private def blockA24 : List (ℕ × ℕ) := [
  (5428429,3142436), (5447077,4255375), (5462549,1251041), (5479603,888165), (5481967,2348229), (5482163,4397368),
  (5488447,4752418), (5520499,4934789), (5539439,4406381), (5542013,3103059), (5563093,853910), (5567389,3468010),
  (5575067,2874057), (5575397,3658183), (5605783,3758772), (5612447,1194989), (5614933,1796591), (5615503,931949),
  (5638709,3362618), (5656549,375402), (5675029,1717496), (5704157,3990541), (5716453,2129897), (5719949,5415714),
  (5738207,973954), (5738687,1290232), (5758133,3445732), (5769917,4441454), (5794907,3641696), (5806907,3745283),
  (5808059,2418264), (5813147,2262511), (5815739,2447272), (5818619,3059078), (5828309,2814123), (5834069,3116891),
  (5835343,3302882), (5836399,2583486), (5855159,1338087), (5868899,4058760)]
private def A24 : ℕ := 0x6b306217250dcd190aaa67f38604acfe0bf8d61c0523a4807443b80fd3b2498f49701c700ae682d2b0fac3bf0f441db925b30edc9d94c249c5717d62e80666322c08518ccfb76980c0290d720a487059de240d6d896bebf9b8bbd006f852187f7f597c4c5a9c5cfd16fecd785d7a478b78bbc7fb34ecec447f464d56505bfe0bd62514c17fd8a6e5bdb124f3b2bd449a9cc0a6cdd5a8fd77fff4673881902807ea374380c7bb0e82a2c7f3ae50d790103944a7615b6bda08a3ba99f961025c523c5601ecbb0afcba81192a6a5273829b7f8a9d4bf11bb77c0c5a1555b77c19456bb87567cd231a0c8cbbf706ead98d52e8fc33034a2080418a95bf2aad26e45f8c5610f0916c0e2acd89e1df408d8d30f61d5d28c509d6af6711369ea0c4eed35a244a8f6c1cddabb347205b30e77178938bdf0d5c77d89e8ccc2ed7d0dd7734635c81e862be3b0f169897c45eb7f3fddd41da9084bd09f04ee7810d87b379a2c0039ad76f924dac5a711411e587cdb5af6ab695f61477052fb1dad1a5118e7973f808acb8df4647467e83b5f1de0d3eeba613344a43402dc5aec6c0db4112a20c6d8e418a17de0d00b85e6cf53ae84eed2e4113c450937f5302d909d2ab6327ba3220f7570d9896c0c3bf5c8f7fbb9efa3a1babb7cc01e974f90ec7d86c7fe1df064cbadf643bd344807d719dc61fe141f8aadc28cdcd52f1bd7b60757a7cf1b41b9543b1a37d27ec43fffbeee3c3c65095bdc65dac94b87317d7e1c3244997ddcd4358b82a8b42fbbc0c28a08c592f983f4c27c1aa155b6bc88e9c1a750b218823bc8605e9d58b230815e50fa97ce2e03b914b9fbe88563ce47d3b8bf2c76f8d44da7401507d038f9e96ecbbcbd3341be8a9a85b77d747d17f2db5f5657493462f02b4700f964aa93e9ae4aec6a71d8e3cb6077fe05b71c8ded04ff4e0a61228f0695ed909ba0862c97ce7e68873342c94ad102b15e4508030ed4e3ad4f75afc3e426dbb99f39a9d23beb8a30d211b238e9feb52fc9692de36b02d269b3b9879d431f2b420cb617c584069b2f3083d6bdb7618bdb17e8bd3194f84e8250ee952a68bc20c79c721726872707d00f15b6e4cbe408c22e959fe9504fe246975ff536b2c0eba21296a8590cb1a3ff6f59544f824a4dc7253594f7e605951d657ea8ce2d5b5ae13deb47236e909b79b2ebbe18d4e81e40dcf1130c1978fc0bb14a663d0a6a4382a1905b65da0d1a1bf581fd908f926db6e72ea27fe8651cdc39c1ee4a4f06c509df067d2db950a86a242b92ecc6117d8b345a08562056ff7dc2578b70c9ce9af58925931179c6fdd7e650b816796a27f629c2a87f469ed86931f499e848d28cb07491ca59bc9c69eab566f55d0bedaf4b23cf4746952c71c3e05f8edcf9c1dc6c7dfa029d0261493754c58a27b9d832c9aec72654af489154964365ec833c8166b1b2044fa9a1d4c44f6e94e7c01f67f9b569d90f5a1031d9b9a8312448559ddb4c6faa3aa189ce80085a478571d76238b4d26121c9cfa20ea8174d32276d35e4946a7608d5e8adec382f876518a0dd1c8f9a1a0b29133e5af4def2f9851a32ff887eee861281ff781f49bfebee143a5cc7f9b6c49a9bfbba1cad7b2c45abc2aa489cd4cd027fa1f528ad741dd23ea4144d3bdd27f1bce9305a64e447133498ee8a25b6503076b15d8cc40450197884a36a5424539523b780db4f906c2c975b0e15ccd85fbd8f105eb42c70f0a75a038d822c26342b927bec49f763f9b9aa4ce0c7bcc72c0cf2fa0f5eed82567d1b7f3c63af438452a196f54cad9051a5e299e906e68f0c3130f89ef97c4cb5a0f5ad2e4b6d40d4bd7cec117cba6f106faaa7494d087354f214c0d16ac4b48e19205ec7d0b7acf8182d4f41d2c29153305f4205da1f213fa739ffb7fb3bd7746577419887064e59f4a481c74bfd1bbffd13f6aeca0ff1059f44c2fa8855ac43e3f4be0a9d1d999190b1babc365dc58688b475c04c624ed33d568d524a017462c59a2db861aa9dbda4cf47f521ba036e966a15ee056c57e607bd174f25cdd8d1159553968873a71ce2dea77aa517f0a8b9e8f5c1e3eadd2352ebb316f8a37181d7d73d233b10a41d23c9f1b59892198c353bed7afeaaebc0fddeeeab18fce84d65741c3482ceade8249c09bfad51f8f25bca5405f65d729f6553ee071a71b0704a79d1ba49f68a071182b4de4209adf8eb83fb7d39ee573f3a33991a9c60ea55dce171d6ef8bf6c8fca7b138e59d154b9b923c735827229220164bda53c1972ebb2aaf5e41f639a2debe494d274da0f0a699a34b2d63560481615bdacc83b3fbf5643f11cbf80bee74d0136934cdcc77e342091c255e92abafe2a2639a18b54e2e7709617d60c177cf55423bec59f97d9199505c0fbfb909581e7e6061857c7c0ec564ff6205726e6dc91c627bac022d11ecf3426e1e6a6cc6ab8f670a0a99cded342e0479ef08f7c5696f475869a8934eb85d75f5c0988831b130a8b413e4d77ede995120418db756ba883ec5258483679410ae9eb4dbb52b83c4b7c9ac12f668592cd6eaf6fd953e5566055cb0e51b0dfa8bd4f32ec045958f846eeb33df0a6bd79990e46fc78f72be6ba24f0439a51cc1568ef4e2fbd313c0986b27cca411ab57e58c30b93677eb95b0d8229a3c05e2808cbc488c2d609f46336286a19e4b6111ce73deb522f298067daada5c6d5e821de4b609a6c6a44f5780eaba3a99cc855b5c1583faa0d84dcf885870e2225d772b5f3920eff448260e76f8a241150249b62c1ba4625f8202e79b7bb8ee0f758f8a97e2bc0d339efb1e65dcc3ea865a89f842408535651516fadb7d6fa97978c950f41ef6fb7ce6daa7167cf74d4922fb38d58c0eba6729cdccbda5f5c161476d1e5e19da8c851ef91aa9654b73c895f03d74a20e86405f647b8a53ec73d146e7c2be15c95f4f917c04b058fd89dde065a57812ee817fb83927d218bef4c9f4ba468e812e07456727e537e24b9dc5cddf49e734129519406d46ae9073878de753fb4c56c4a309391398425c66ef841a116284db9fdb5cb1dd7cff8b2462e7e32056a6ae94528d99f622f8334119974a89681b5b57a69186ade470a7c0e762c71281e8e86fc5b4104de7dfb56b19616b7547ab81207f9471dde76cf36989a1d2367f529abf0c40bfac2b4219a2aa11ea41674a69e50cdb4a4e1259a55ee361ded90998279541b9777a198b21f7177ab2aab8aa7cd6f4def68504a3c0e77efb2a1a4d26c3e786e99c03ffac250d0684dfaf87da8bc9172313a5048143b8bb4f7b3b381d6a55ea0591246918e485042cb48967ee61a6d0f1b9e0234654255620bd2ab746a020646326032ad38ef4cc117365ebbb2584d700dc35a07c8badba4c2de03c3d70795be1d4c3c2f6d68f003f3ada25ce40572192200ca1674adee97c0798b4870572775d0a395f
private theorem goodA24 : regular A24 := by
  have value : product A23 blockA24 = A24 := by decide +kernel
  exact value ▸ verified sieve_sound blockA24 A23 goodA23 (by decide +kernel)

private def blockA25 : List (ℕ × ℕ) := [
  (5886499,3250263), (5896277,462462), (5900399,623092), (5900987,1271198), (5908327,4542649), (5918173,3864495),
  (5928899,2910895), (5929747,4252274), (5937167,29071), (5975023,2323305), (5975903,899662), (5984939,1132976),
  (6008983,2577166), (6050339,2170457), (6092843,961431), (6099029,1904712), (6104807,5015306), (6138347,3272330),
  (6159947,5836552), (6168989,34238), (6180133,4055508), (6184559,2690717), (6201683,63734), (6210467,1767205),
  (6222479,2786994), (6225719,668930), (6234827,5185351), (6235727,481858), (6258859,2293820), (6275603,4438835),
  (6279907,2763529), (6283397,1757964), (6301469,3936540), (6312739,689512), (6313997,580884), (6315557,4695696),
  (6325699,2564591), (6332507,680422), (6356003,396276), (6364789,1826697)]
private def A25 : ℕ := 0x19634c52e3d0403af4351bf7614b6343e2b095f5a551e0c8e703270c5c56dd3eea11bcfc2af0a43aa9950c845131851a15fa199668c048978554747c6edda591f9f187b8ccc99a742cce0c18d0cb5217fc5a427346f94845175a0298506bbc7f5dc0d119d781b72037beb930fbd7059802ef9f3d9155671fb93cd1a107ec4f3bbdfc28e33c4f5fee1cedc6a74d801a8c9d99bfb07dad60fa7c10d7ea1f5fbcb2d2d1c8fcea76581ad90f17014029878b9d7e6dc6c00a71fcab29241fa55d975792e6c144ddaf94595b8c809c06c3d4845672c7479eb60eeb6833263acd911e85b8242a268ff7a1d31773aa30265d131f7c43cea735e9c3f52c8cf2bf8ccd5debcb467f979f69ed91b408a86453b6d87ea896861ad3fa5c2a38960ef694c8fe429b9be20f059334656480196e9dbaa2b279f0168adf19bb5da0614acab26f6e5da4b736208d6aeb58149c5205b36028cd544a2d066ba95d9485e76c8f895f254606328d65a343b46c4bed8f8c2b1f3b39cdcd042b538c4b572680a6eb102fae2b7ed64238a91a7eacf6a4518f35922d976b843bfdad51672728856b05c05a5a0a642b1453ae290902832b88f330919ef0b1516f63ce24a5a1cb7da6c74b4acfc23e9df0d9fdf9c6e93f9146ed0179b2899c79dbafcfe3131766f32602c2b9afdd8c5531ac1d40425a7fbe564072370e73ab2662cab536a5bd63cadefb2939afd6ee9e8c0e1f4056687f47007d0731aef9dbb1a0020810d27cedf5dccd4fa4d53a05c4233089eee28bcdb646d59cace6a9f19e3e519948cb13caf7f865334707e3b4aba8b99ca3c7f3c06436251bf2a194aaf479d82a8cbf247784b712bf308f650b27cdac723ebd4bce1870d56ba7cd65d3f32b5b593e77fd3631a64392c57ad129dc2fe097e8b0df7f1afe7fbcd4fa22880032edea2414bff52426e1187dd2effb0ba7d631dee1f10b0d658ad39235ce38515fe5083fb2dcc79847e060fc6844cd2c0214e3fc05e07cffc0fdab909f83c4ed7cbef45b2ea286810c444133a9a24ca0bc67a9d96a4fc851bb3ec9fcc7e8898a23d34195564cd02db59512f4187e175a67908f1d5b47b920ae3680cec2994b4d6d0976ebc7eb16e83cf3c272618eb8197463264c6bf593f02950e3550b55c9684604ae35a25a3ffcaa839a4baa9fba6aa806fef64f3167c72e45b6e575793fdeec897866b9669c31d321c73f51f56a7aae9eb2d5d96fb4254724c4092da5ea08ba3eb1230b4ee4eaec11de6f8cc83ead34f7964739d863a8f1084a11a55fa82d99c2c09fb96019c025941b28d78b729bdc693d310d73a7813c5a60e3b0e971b8e5e8af7af2da1b7c7fbdb0722ab1422308448ac873b696d4854b54e4a51917eae31d8e263c46c32a258cb95ac24a938b4cd4913eae1d27bc96cd97a2539b57e2a5bc6eea0860755b9312ad17aa8df1af2ee6715f5c399262962331b1d790b6aff31fdc4887b7f701ce825dfd8bedcfbc7cdac502edae549b398dd8b5d95ee3e219c6f80f42af533a2b6c23f8cad297ec1059e446a70b977dc8228a767436d1036933e5dea9b7ae68c236f0bc573cf8edc06b6072ff20468e268b0fe215535e5e9474b848b71f964d57c1aeb4dd3df871e24eae2b8536be70a379a9b5bfe0774b7d10ab506e1c1b49c3e7f368ed64f12d61e63a052587310ee965f04458d34ab921e11a6b7a2c3c7e6f6385a92db8f82204c95fef939c6372cb51981bd11ff7a638b1f8fcf803d0589042c5f4db376f6466c9f53aeb970fd9dbaeb86ba8af5e0ef3d745478127bd57d4f9d4d582917652e4c2d913b6cc7c108dbd6aa0cb0638e335ae72425fafce3eb775e155e54da68e2ef5aa6731a2c9a3e65d49bbc3feac2a5da87893bfbb32ebee657d28b4a48028258210e9b935d79c210449fd3c1ed2d90dbdcb463c36fe380c4514c0dbbd7368b5ee5ca055d003647984153f48ef98d918725d2e0e145128a55facb413920d7daf6b9bf2906036a45e1cf2bc35cde5d1dcab02c79a63a1058b67abf8fb4395a76a4bbe84b3a8d1ef6cf59fc7bf5ed1256721c21911adb689f39e9c05fcf594bd6b8e1cf45cb541031188c18b878a3fb8ed9a6a3e4a777a128c60a2a077410a9ffbf8f665762000970171dc01c5b759022c59d6752d33aac93440d3a735f1f37f9ea7b9d2767315443d1057cac117516144835a02728bd7f7d5b1c74b59320f7e2f9fc08773ac0f6c297846b4359a0814c085fbdce8265133c73295686f0c71a99be7ae6a9053ed11b5ef0eed1db03eccf2d3b4bf3e26cfa1538ba8db8f10b1670b1b887d366b533654c3be534a68476a6f2f9f5716c2b3f662d441ca904a56187dadaacd4c91cf39c115dbaf7d7b42526be921b81e052a9bca70debf0381b01eeef974472df601a4f1d6292555dc8ca9c4ba0eed3ce6558ed59013fb60810d314a71d103cf513c1eaba86f8a8132eeb043b7af21b9a674b92273aaee345c1dc7cd49296195c32135ddc47063b7d8fc7dff8baa637294b2e233b097a9433b937d8f6040485f6c1a3bd613af80bf3284af2d7c4a9e9cd40f540e1d8c8faf8f1f13fcfb93bf851be422ee79da43a8ff5d4e6d6b48250ec81d94e1738870f2d477efde6740b4a7627bd0f4b26d2306c72e0d459aa57f11c52bb839d567ff48fcd9964abf4d166ebe65679652eeefc1f04e10253d76aae5a7fd281a2e53b434731e25299208a67490c53634bbfd1f007ec1f4d78d2d0ee7fb88e7dee7949e8fa446336efc744ed1b1da118f983f9fc2fff980338575a577a43ece937367cf90f09b3b56041449ee5156bd0975d170c9a91732ebdd507606488f94a6b4d5553232f291624d21028aa2d68bfbcd8d184cf88ec44f683a98c2fe26669712030d3997e6c3f5b513a6ae90744a54b89c9afcab7ff4f8c90b63cd8a2e97641e88d4138d57fe3649332eba3ce626d79cacb2e788c0854baf706f0c229c4e4f51da73fc09fcee727117b79d4387d1f7f040f56050bf05e67bafbbc69494f1e5e487081ca0d5fc9b80dbf85b0722c5740033a12aab048ac18af0483432f62255a434f0008151d9bf57061b6f01067dbe0d52261d9f6b0226986a22479bc146f847c380d63fff6f6622498d422b26cdf256365ff566ee8ca16dcb6ac1f754d09b44cf731fa936300a0308a914f3be818b4e975f3bb07665de55132ad5bcf3d13a18b3e5b33a20cf0d60312d9fe160de5061ac0d1508f9ded268428c15d31416917128dfcdea56be63e0bf1c4052bb9e0710d4b9fa71ee6431053b18f854d2fcb9264cf990ff7d67d55395012bca38ad26705dc23136ffe5b0c5694313c99957fd9a352a2c005d99000f5d40831d3dd9f00368c8e3b2b4070691ae21752b7bb1950b002fec1eaff8ac15120d486d0f1d48d47996bc2dc2163aa3a18853b9339f45771e717419601162119f6851182a25b1b1e8f51dadc37a0de5f8b69e1be670a845a2b15225e2e2f14d0ada4b3cb3696b6b2a48188ad619ca10eb9a5de8dfd50a304d234ee89fa673d6a6b63ccbce16d0ef133a64774c05f82eb4dcba28b56b3b2ac152a47413caf8fcd424bdac8347bdb45162a04442be90ba2bd7be098591841b3
private theorem goodA25 : regular A25 := by
  have value : product A24 blockA25 = A25 := by decide +kernel
  exact value ▸ verified sieve_sound blockA25 A24 goodA24 (by decide +kernel)

private def blockA26 : List (ℕ × ℕ) := [
  (6367787,3372414), (6381139,2541304), (6381799,1616579), (6425789,3711649), (6462947,1098447), (6471239,727997),
  (6488429,5418592), (6495947,5167448), (6497683,4122010), (6515189,6242229), (6525149,6292546), (6529813,1056529),
  (6547637,235841), (6551387,4848803), (6558323,3165912), (6577037,3226903), (6594869,1450360), (6601039,2954601),
  (6606419,5196015), (6609299,1081258), (6615677,5939410), (6639629,5731572), (6670637,4211840), (6677789,2493727),
  (6692507,6630467), (6693773,281687), (6702053,5336548), (6702347,447385), (6702359,4995130), (6727943,2986538),
  (6762517,2940178), (6763579,976116), (6772039,582803), (6773189,5490202), (6778237,932044), (6783739,2581337),
  (6806893,4758113), (6807607,4806779), (6807613,4525486), (6821207,4690813)]
private def A26 : ℕ := 0x80ec4308114f923c3e9143e49051dc892f086309c969a404f70f91018596ca57066bf6f0279a797f67a7e7cd81ac29ee7f1089a481f5b77288bdede1c64a1a253865df538263eb253dfd26ac0ec4c3134c82b095db66dfd885444855dfbf6c9dd04a02f9dfcf8e2dc06d3d28c90e56054e515552ec97ed2e19ec05f98b42811b01dfcf9ef7c96c4fbbe6f91440db90c6a2cbabc503693b61968ac27602d7ed041c85b18733eba09cf12bd5fe39e4366b5e278a2ff32fe8647fc91a679ed02cedeb47d221c973807b3557aadcafd3d54fe9643e73bada825118d88ad57aea35f6590c7bedc7ddf35ea22ba341a43ea601fffdc73119d8aa9c4fec42ac98e58d4e9e61a921fe16e3e5fb2f42c291e15371e1490f23a2d3cb8c3c8f96b11537e2c6e5b0f9db47c934ef37eead75b5a74331b40020a07ef40ed9ca1030b1a6a6027bc66d2263becb1bfe1c99d978f874f7d1afec1e5d4212e60b1d88b274a569dce6fe307b3a3944d8d8606205d6bb674957306255893d2270a991ccdfbfd27d2ebf0d874e4e2951f11eb37c56e2356898afed41987c70f9970f5cfeaee24f89d4b408b3976daf07ca466c90dc9314c616a1f94b9a65c3229fcb52bb1c68bc6308c6da9e5a5e52983f7f4412b75a68f2357473bbe1e9a712f75933a19119efdc16b6f2236e4ba9306d5c458fcce09122c2f37a34df9d8047a1695c31c7b22122f47f6fd860d9a72c00657723ceb267a8d873b9fb1acd6df096372c10663cfad0b739b02d9894ad610f4e8cc0aca37994eb2e9fffbfeb44c9e29aba50e5c46b1332e93496b262bf139e1a63084630bffea59614f7069c86cea90042c2e25dc09b3ccbb66def5f3305cb0ee5b0199c4701092bcbc18a34ab33fa302a5fa35d45e30558a0e8031641b5937ed1424e73ebe7efc74fb47e32b0b87b4f1d5e8bb63b72f1b3d187a98f67855aaf642981734cc4e2cb72b220f7ce483429fd6e84748a3f223fb97ffc95fa0ff7c469139e7b3a5e7873a29be09002af178643691438200ae6a024845484e48487571f4804a66d90121fdf8648bda894d7c5084b67e375a104c78af613b94d1dcc19fbbfe8bd55812cd18708d13c88036826b01300027c2b556155e20f4224331ebe4c4b3efbe04f51ebf4259dd70bfca0952180d632cf6ff1c740af3197b797ce59c172ea380a54adea66b4708aea3bfaf5026fff0abb711575bbd4db0db73420eb7bf8799e74e3e5949a6305cd5100128f08cbd5a20521d881e46a4813ab7d1a5ffdb0fdb049dadae8a3d5ec04ad4ce44de08609af6c143367ae78b054a10357fb20e8281bcf9fe67f6b8a30795d64c290e8296804c0fe1d6b85f189fa4eda895fa3bb08ee578f2b20428515fc4240e02f7930652f7721780dd5b5217a31f1dd818abf79fc24e92f0e21ccf32826185be154b807226730d848cc63911fdbc3630c905d32f01d220f74d3c672b08552da1e7d7fa3061484ff0127496661077e816c43d9a01f218d3481dc38811fc2ceffc0b4bc240f89326954c5fd8bed0b6aaafb2bcec3958f22f672621ae3034bce31b8fda88816e795f128665d37aeeef15fe8e3e7e12937efad729ff96a901b384008255dd17ba6dc55d910e911d45081a42fe4fb73c5837a026a0fef8e9c5906c7fc59be67c51d67a3bc60d1da8e969c50c16dbdc4c329f680fdc4a57b0b032297811d9ef6abadf8e0e4c74065753d99e4a595cbf09dc5621df77a6c341d281f2700f1165b050557bccf8463c472113925aeb22ad2565f1b576c7515770fa6be0eae6fd17d21bd1d821db771742d8b2a3679dec01046842e21606ac93dce7fe702bbc4ad1bebc096d7cf561e62ee9a6213c403475a548bc7bda2017316e46b356cc961a1f709c10d1b05da5d61856e4eb09d52fcc1b53257160ed0f05faadb444bba2a14d6953420348c3c45acec8239c550dc888dfb3724a979cb2a18f27c301e0526ebd2b8d44442ab757582d0f49a63ff89b11d926a4e988282f088059f558565994ccdc2330be638e5fd66a948658f7a516714db7e1ea7ac686415a998df9f25699643e4f0e28a5c905b2b78c69f8ecb9065504c343c7c66d3a442b5beab70e0eb42f5e1ff803f0d3a0cbf5e8ab2df7596894d6d6228c8598cfa3540db62f45f998fe27ed916a105c42788bfefe034277fbaa9528acf6ed6d7d25f422e3610908ea826dff2ebd9b12c2ff48b921bb846cbdffa45ac538978542f8fd0a7b435cc716df5e895c937d730bb033fe03376e42ca3ce67baadbade8faf0fa591c0fad8aaacb4533947a99912aa9aa2f2f53f762ce7939b38e449f760f7b1dd8f583e9d39da2d5939b4aa42a707082c61ee104b952cdf3b4fa22634a4a9aee4da46d67c6201b1fe663f6b4aaf37a25c318a0995d8a3365a4c0466cf5660ec0b5278b526be605ca7025864801a7868ff83f1e015d65a636f74216709ee389233a1ddddc1bdd31380e5bff19b031941de8f32e2a853548f75aea1ee0fa2588eaa31cd8b0565b4ed08451f2937275b554838c60347b219ff87956425a28545102b84f3fa1abda727ba3e037c5bebb56b081ba6dcf03090263cc22bc12551d14929c262be64e6ef042385ad484680fa7e59633270bb86ace42b5ba598011e6254fc069f8d71a8b00dfe459f960eff846f74ce22a98564f8cd92aee7426d6c63c72d19e96ec02532d6b73374e41776fef7d9ffa3d649ddbebb7f6defec74d40f30ef46212135be7cfca52d261a72f6292a319b1e8f3ada35f94b5841e68c10b4700c72ec848e5d251619ccc5e21e6af4a5a4ae8336a7014453b39d322cac5fa6bc35226af47a41f59f01395a22ce30d31c4a5ee2084a9728f6e6586edcb94f31e14af2b583dfce8b5f9ae6cf2bb9f119b737fff458ca71c3abdfb773b0e308c681f75678f61533e012e962aa9ceb901b0510a4e020ba85ce2620dce72f1e140b7226231a63ad5a57a07c42ad602d5969c2410002059bf4efbd2a29f13938fc99f88a43fee50aea2298315cd4ddc32c166bc3912a2c4405105eff8ce7076e91c22cd2dfba1c1a776f7fcd073d2002f9aa8dd1597eb6632a8c80fc29027c4390b61114b07b5a0ce6983b554ef006316c41d83ca37a860224e0c7a6407398779c298ef80703f0dbb6fe8a81b5cdf4c75eee4eaeb5d309b9a7f0bbbf4b6b761b2a8fb9bd3712324b21a1d8db7bd2e2a0655d5e553f2ac3c91ba79d04b7ba4a5f69cd20618978d0d150fabd710edeb50ad00efca3b504bb184e84ebfdd7aca1f273ffa1d9f67e15386b2c4853a06a3ad7b6fbbb7e57971e3cff98156603a1764b1810d2413a96f4578b07bb0eef64379915767650ffdae7dc94a50d05eba5590a45b252888c3de42d6ad2d299ac9c0c5bb03e98df93cd49577ddb0e714a84ef1d9906378aa5431b9c8f06e5954a88160f49c5a2aa265c0633d164838d34f8dd5f1a62c4136d66476cb796cbbd1a76da49ef7dedbea9b73fe448f00680a4304559732538054281e333769be7176b74c9a080ee2270255c9110241b10d17a268c15997e7cdd0028b01d5c0e96b6b221949ef8cf2b74e3a7049ad9c30145c3695770b28c76621ba04672a58ea318e429d9826119f6e4899dc1e1c4e9e8fdbe5937e5654c5ad455348ded0816fe429dff806359015eaf8156ce5aaf911cae5604b07b76ee2fcff296fb309376d71d4f75587646880880bafd731132804c4835156adf7aef63f27548f9072d648e658e1e83f70fe7fa744a557f79e51f2b22715
private theorem goodA26 : regular A26 := by
  have value : product A25 blockA26 = A26 := by decide +kernel
  exact value ▸ verified sieve_sound blockA26 A25 goodA25 (by decide +kernel)

private def blockA27 : List (ℕ × ℕ) := [
  (6829447,4355650), (6836407,6378281), (6838927,3908721), (6850589,3677967), (6851167,2786511), (6863117,314811),
  (6876539,5051614), (6888647,2332664), (6894439,3559118), (6899099,1394917), (6902293,2648755), (6910159,900235),
  (6918749,5295630), (6919973,282750), (6928349,5471181), (6986383,1440421), (6991973,1599974), (6994919,558633),
  (7036123,1511395), (7113319,4788447), (7122989,1960441), (7125299,6890940), (7161379,503216), (7165787,563766),
  (7188173,5407059), (7198187,7120824), (7201157,6732842), (7207243,3331349), (7224197,1564522), (7244723,3239120),
  (7247717,7045950), (7248739,331565), (7261157,1450523), (7261973,1937910), (7306829,5001864), (7326047,4125864),
  (7338557,1479456), (7341629,3664951), (7364563,5490772), (7370183,254650)]
private def A27 : ℕ := 0x2510c3890d5d72aabc20a9492e9e83fa7470c2a455a9d4db739c47d3fec917b504dbc1a794b3460bb5d9ddd01fbc282c5501bc684145d2118fc876a4401531d067e9220d1728842f3e4e96361bb8d42e443c577aa151f14cea1a0bc4924db36a42f0148b919fdbcec24131f59a99deed21810a61d154c91abae381d3a012def4072e7ceaef324d8a1ab3191b5888537e7a6fca2cf8aeffcf3a6a83834462061f63c6d19debc5729c796ad46af20f614dcfb1f4ed608b3400e54548a442c1f5661dce5c830b9ad055225a0f27554c81dc9940884045201a3452edb54bc978052042024b9cb00aa9e3cc561aa6651859fb898eb1880a0ffd7f8ff48462fd143a5d132b7edae611474742b09a99d6357dcff80f88adfeb1551fa59ce44c8c7594f7c63999c16f7cb153a77daba837a2f74f92500fa91b0889c06fc836c790976c081e2b95284e3cee3805663b992f61374e961643ac6e3677ad5dc88d19bf102fe515517e7a9502797e1fef81d8ace4b873339d2518528ff008de9b61541436d0528586274c4ec1a8f748f53e14d87834c4adeca2927fa815f8e7945bfbcd96c0ff1df88a4a63da08645bcabc0f028439b4284b30c3c4455f5b9ceac64de1ba726b4a4e8ecdea70675ba6669a76167c45d5e2a159b59156362a5a4349daf73232b6c9bd290b19b6cc566a0763e683a167ef85809a35758a2cf0cc2979b83c23a44ad3ac5436fcef2f40a7b088bc5f00aa1a6beff9d99d28b504fe0489a855fc871e6b6b3ffe71ea650903fb6337f778435a7e2ad0d0da8fdaf67cbce25c8b33d7d42bec8054e50cf9aba2fbfa28aa135bb1ae827691b37ebee27abb669d34253dc9c66b0a0c8bd0c953ed49a76ebcd02a0655cc7b926b66ecb87b76be9dd3a57a82258b84aeb5ef10bfa9995789617445f5601bcce5fc4372a53f75e94e372968b0a101ecccebc3782078a0a9867f844d57410a6f31d0f1ed95971f8c132758ed760e9bbf5b4d97826e72c62c68a2eddb6aae2d70a399867d3cb18f533f34a613066a2eaca1cf0b73187f91dc4d37ed832f5f55bdf963da2af2042c4e24b827eb9bfdfb19240119aefb96bdd2edaa9b5e2d49c6aef0c10e239f5f4ad9781d046afe731503f43cb26403308d44adc2cfab3daea0ba57f985bf5ca7b861ae9a36aeaa5311cefd3d2c91d09108f3dc06c3df280c375dd204a97373d3c10bc198221ce2781fd48bb67862f33ab0adad4840f4eb0f264bf71b01e91f60c4594db7e118cea62223a451ee537d49bbae295dd08e96c9cade9549eed478df9a7d0b85ca3f757e3dc37ba634b1425dfa9290dae1b777ad6c62d56dd5310821c30afc7c773749fc0f868e3f02eef20f1f06fe42114adf4f992dbb1b3eb370ffad1adb54089fe1b4f7fae94f799fe01c557d3c3b25bad182b743859b5a1ea3d88c90fc4c02d2d76e16d47b2001643014da79700f468c545d4e332bfbe685ea198b2eb06c0f1a9b15d7a748a3a0aab5e8174e9bfe6cebeaf7d13258285f0f9d9cf28eb0f9ec31fee1fa97c2d8c6a437e4f99bf123d2115dd8c783fceeaa6628a0dce5a3f2ce7af6f1b0dd6c49f645e9760d0d5463837f22e8111963e7cd9570427023683cd2635373391714107721da44bc89e0fdaffb9356d17ebab2ebed999d16b1678a62ec0db30ac1a0d57533c900b5a6befc8f9417fcf66c0f97e1421021a8dbeeae021b986460657ea78d86b105e6e7b8dd3691228ab1cd2774cab3e1c3004cfe06f0ce878c3f06371140ad0030b756cb8bc9276a4e9bb5375d941c811f60600bddce422bea9115a671fa96f806eab7834478ced940cd371321da949e1cf6894a1c31ede5f3ba7ee12171c0bc520be7017637d107df8ef5b846b9db0bc7a595c5d6e0a60a55296b10f05c0f081d5ce84d4ed8b2c60f9f7089115422c441f7c1f557f779e9c1604c3ac2fca38cdd22a357b3811803449b7eef290f9074335b0bebf87cadb83533ba5d5381c010cc59562bb27b477e09c307cfb74588686db0d91146a00030f26d6e1b04db49c31460e83e412be9a43f9c30496468f04110ad0e125c1b9607e1cd11385f00da3fec451a841fc65c73fc98dba5df09ba04369c92b616300f2155105fca4d1e4a10d51548283e612fc43d5383285269db62fe19ac1357097afec0e17148210fb73ab2999bb6314c34e597daab12ee1ce0da5b9fa85e309bd7c34ab4bf3c1b2368e28f675412b544e25ad2e97034e40ad56836d96442a0fbb8779d0ba5a8020798933efcfb5862b97c64cbfbc6ba560b838b1b5bd6ca1d86474190eb7123c0ee3c70974cf9f7e4056d3267f61595136b1717162e4fef14116cdb85ae1c6e0273776c8144831a3be9f6dbf6ede73abe86db30389ebad12b31870a46159f287b5283809193cc29015401ce1f1450ae1539f1b2228b0259f8577cc8f8e076a91948f3117a6caa120d3b7a2a61460602034718329c5388dc90e84617905ece9aa3f99b34abbd10fb1b04a92657d1577a332aae5adff279401cda6223dd3727afac62433b5275a91102224c6af3ad60c1a2c89306c3c3936851adb6da423f050c1d418266dbdcbf1c427689b6006ed8b7ab0e2b314b782dfe25caa1e41c20738a9391001319bf8a0ceccc735d058960c431330790c75aadea2ab1270e4bc12fb6cb2b4905fb9ef0e7a597c84d1ae59a90a801139b8aa7dfa942fbd42f237b64fe505c08f29fcf9b298a5564e1e1b23798d92a0d04915f913552c0d55bbd6758638a58678297312d7728745438bb3b17f485ba0573c516e7629b33b8f97de21d400833536ecc218881163c1063f73b69b28bf822ba8d801a467d396fe85817c09a92a43b0b20c6c924e2436d42576a555e5803bc5d999af115194f92bd0c8e685d1812dcdfff2b135f74b8d9f74d32f7cc2e30bd3150ec5a5a6383d5bb4bb519e48ad0895449752aee42460c11d0c895bcd9d061e91abed9271c80311a9be4326bc2b2a62979373593686c1c2c2f1bf20459e3b4225e3d86aaa8fc71dc6af9e7fca5b38dd6cdab28bde0e8c527bd9673f2fd96c8fecd2274781763f33ced2830eeeebfc3a4d1f766c14b05f39313ff98da7878b7f1fb3b04b3ee8cafab54a91d06b0e4ce56f12aeb097c81d77bf759c8897bcf99e7a34a33e47b6f2f4c1b8af15891081c405624b4db8509121fd4f6d6aa01849ffcfafd0b4049dc46d12d54a8211aaf66aa4faa7f0ce628bfc26f0fca6bb7979e457814e282ddafbd607b020bfe20a1a5c8fe12069299c890be8af2485974d5cfe583f67556766aa2f0c7204eceffbcedeab9fbc209ec30151d6ebda2442bcd2156e9568de2c82826dfa36323332181a7c045691936e648c6c9a77fe03e47152de06c478a5256fc786cb959610c0c12cdcbb3b0cae2246d944863ecb0fe8d7c115f0dc82347eb12ecd4eae13ee218e9c2a0d83cd703daa45623549c0803993b55dac10f3e85cbcd20e6ac895107214c4395d31a3e6cfd63c4843dbd9628978c27b17e8c926563ec40473a3cfb76ddf4bd73f097b16c8564cf8d7638a5e49f38d81730fe1cb6b0eb4e939eceb91086c807b45c28d3ef62d9f3088d40a478750370cdc05f9a6583c58312c15b06310ea50bb1135fc0bf94bb2a9140a303ed5bd248164d5b68db966081cb1c1d2762a0a3862ecf190f4e5567faac82c03728c2421559043b011a31e0411c198af84241386c5f8acb2345f815326d675e66728ceabdc37ed95c2f0c23aaa06609ec470f6862cd7b8ab9e3108d355dced05d9daa1f1a410c44357b2c2ac53d2c971b7e2e8e106fd440cfff1c14154c2eeb3a05c978cb93f3987bca281418ce74df1abd22378759669cea31ff97904152b3d2352b9ddc15000ee04b9abd2bff84a780b233604b229c87216e3b027ab9128c68ae0953108374412e69f8337d3
private theorem goodA27 : regular A27 := by
  have value : product A26 blockA27 = A27 := by decide +kernel
  exact value ▸ verified sieve_sound blockA27 A26 goodA26 (by decide +kernel)

private def blockA28 : List (ℕ × ℕ) := [
  (7372093,2472373), (7422403,47657), (7433719,1449600), (7448303,6560214), (7466747,380789), (7472627,6439856),
  (7475159,6575991), (7485623,3382885), (7487573,2624159), (7495307,3140514), (7499029,5973258), (7501867,3989576),
  (7507543,902887), (7507579,5359166), (7519063,4627232), (7522267,5709111), (7529903,5655627), (7538933,1871747),
  (7603213,289036), (7612063,856952), (7651619,5559140), (7651829,2701122), (7677823,4778034), (7696079,45922),
  (7789399,5377780), (7829917,1574600), (7829923,3756253), (7834037,946595), (7851517,7605844), (7878887,7458030),
  (7879799,458263), (7889603,3179367), (7894669,6362776), (7923733,7041033), (7929443,4145839), (7991957,4928811),
  (8004463,3506249), (8017927,6969998), (8036239,1157499), (8059333,2876907)]
private def A28 : ℕ := 0x112aa6bdb2da2431110f7a571cc48af4fe6c817b0a5e0c005a3b52b80c1e42c3240f6eb9c3b85c9513f849cce53b3020bbd0c72cbc20fec29d666a952e22ca763781f97d869519d7219128810ede0e53b125a29c5b04133a1f208919bbed1c7463467d039dc8fdc7436fecc2723024288c33ee1261188b0be355a2873660b96b7526c70715539852ffb203ab94def510389cd5cdbb2d57c55a48c6692165ccc63eb153fb93918375bda32b15e72faa473627e1252c939bb29adb6ddb8100d63474e4f0e0dc1b7a37aba5aa448eb9bfeb60b1de681db87d424df12f9514a82db960fc75cd7507bafecc7dfd4eb109548301a411a99ab05466e9362124351c108a0202fb930d1c9d33b164028b66aa358f6e881b330846be99bfc4fd7d77c4eea5e07e68455a70a121f4e69049647169e03f8fa89e5d0c50f359a2c48610306c6ac32953de8f138e34f62523c686f343869524826af35c4350a953a8a902b1201bc9402e268ff83ae48e38270f23377c00a72f8ed56b87520813185003ba798ff384845213f0ce159b5e99b5ee25668475617e0794ed49c5aa36778437a56287e6f7299fafd5afe9ef6df22ff5890f9d81b8f55707240331987ccb6fae6ac9c1e6d777bbdfae623a6825205f469f4013a53a9193b41307c0043bd3fe755deb60f301f94d3b139b7b6f5e5d772c228d247d2a3804dc6fedc82307f3969cb5b5bad9107a107025f3cd9b63c26eb3fc4dd156c4c923f4ccc06f3fc1217d1d9191d2ef03f7670bb55fff517ea978dc34425bc1816353805dd595d67c051abb8a75522c1cda39ccc316697f3b77898c73267f1f61eae9b657006fd82a77d1eeb214d57aaccc57e193cc1b75bc927c3868d4e52a27326d77d068689fdd90278b8a6c444a6e4e7c73cc0a5ff2d6a30450e277da1cfe6b4399e3d7c66fc13dbcd2e1090579ff04e93a668eb68b616eedfd93b57b245305bb1e457ada28e80490bc42f1181f4ff758cb79c9c61bd99b61503ebbbbd37b24de3c7f2035abd3af627479f97205213e85fd3145c539159ab3052379b550e7710fb9486d98385914992ab22da7074245f26ce88dbd52b4052bd2e19588143209a672669a23b11e1276a6d82bdf693aa65f39cbf006512abc986ef9905d4c00705acef7c60c744aa66ba92bc0d97e98e0eb5614ff8928df2b4c865d264546b558e66d918955a68f750e0bfcdfead7c0043419fb0a7f22aefd0eb877a53ce8081ae287c5747e68e725bd0673d9768f3cb5425db567094b1f111617f9433d6b13c9b000aee08753ba190a3821759fa686880427470285f0ced5f86100d81e1725c55dae3a477f8030498fc476a87ee1d6dd7132bdb7201c58758d384cdb18d93043ea4e12be31e5400ce4d588afe71301cde34ed19facdb09bb80f7080b91cfc6a08a1b84427924847b75587966d276e73082a8c2fe809b970b8ed2e5c1129fb1cf4d84ea3bc8c88b2d6bc1044b1f3d7af4b51ac8ade3820fd3aac12776e8fa05b3ff390a5619bbdf95c564a72213b152d5b0e44b3d9db54f2a3e7bb2e07f17c8dcc802bafcdfe517a6129994cf7964c5d9d8fb248c834cf371687726f8f3b6d827a27ec6655cdf33ae2bfba17b1a9e3f141a35e1de8513238678976fa60d22abed601aba3d8f7a748109439678defdf6435bc0cc185d07eeebbf1ab7f795286cf5f5b1e9fce5466675fe10af9e4d13a04d2d91b1bb73d9861d22d176237fcccb0040411bcb1024bea6dd0e59616676a8efcc68d9b5f6fb1e32271fe003e5d4140e907ba61c989b375f92e0bbbecef78d1001e65a315b7a6883e39063e076c9385f18f8dc6cff4c5ad91c7bd3832338e88c75f7af86440c81224f60151f35171c86765313a343be105e277ea0f62ccfa41e71722f20e7a23682b94d52e9182d9fec2fcd33782c8bd432c8d70940da8419915fafbda3913970383bea6fb830146a4ea410533a9576dcc366b77b33668b6f1a2b452534c535417c13b91fd91970b085ee3a030cfff8a65abbe28570a4724c4e3fc30ec53e9950201d3fc426ddd74f60fee8153a4fe6f734cd10295767fb4380fcd50209f800b35e434bc5c0e64adc7c5d8257185df63554f0ad2f19fc17646b1d67342e504a67591af071200ec09879fc32f0de2ccd9563198801f1594727234db78e3838a36738b4e3891c3072163bf9b39585e898099dc9c22d5483fec72ae9857384b5f3676eba2ef36a41fac1bc8cd3671dd6e0561d1f052755cac126ac8197af0687c82c801112035e4041e40066626915e62eace8a30f47bb429a765923cb9acb58a21a5aed785ceb94c271397c647cd64371f4653398884a5a320ff4535eb49411587ade732b1207ef3dc0522aa233bf705d19efc49e2341da9b5c82b210345ef6c43bc111d4cd8d4da6aca0726d8e6f34a16dd727049b7785ab6ba62239764e22b836cffec6610451144fae95b6f5f4700570544b1e0279c7481157afc95efc35fedf802befc59ba70178e6ec1a3a4effef158b91447961d8724ee895341ace98598c4512726617cfe848c104544413abf938baaced1f7af0f9d81e019344d90bc0c2adc732c9afff37cfeb8fc3ca05531ad8d57de3dc284a706c2dd2c5d1c81be2ee5b89b53026291c10195e5a304bae155ec7fd90e3597af44129ef0a6aaa269a60c6d0048aef2f6e052f2db8eaa3a9d0872be78d40817bc26530e4f39ea3360af04355898c1b820324ee124688fe9f51563f705a7d00034b3d2ab67d9201b2220cc134d994e181b1616b57e54333dea9c40a7f84ea8b69eb08ae1bb139714ab46ccd57cc956960150581263261a1daa9468ef856156ae29e26d64e5433a93c0886d28864a7c01b0878fbbab34d46103193b878160c741fe1261bc87c2ca64e980758b87191c8f4231555c95e1de9ae382ee43c3c474f4e935f9b53d4dc91eecb3b74974f733a924f64b0dce120c948a660c4308fa9a91ee52df16843b04df48b9cb8d1ce184991ca2b6d2500c6c366515ad05b7b146dab06c313590f961857d6861ecb2ad3fc884f23c2ed55ef2bcc28617826791faba61e5be14b16c55d9fddd6361a2ffe3e4508904744f2ecc7ef4243715a897b98b94ebfc7fe303617a899a4a1655dabeaa754193b01f78cda303edaf48bbb159046a0207c21c5a43c6867fadb682f76a9e0d91336c20e17d05aa1e171ad75c84035ecdf795d05e490e8c7f4276bba00a9540ac1d31c89ef837139d456a25afdb058f7ea701973332ff9430365d965357fc91dd6c6cfd307acc07688b6a3cfafcb513100129919b97cb9329d108d6ce025bb3ea16b994cc1c9a8e0f1e16b324bc946a4a073172fd20fddbee6380c91b81ff1a3ae61c311e38566cb7e79d3cf7cc8e0167647c209eda57a4b3884c66ef9d9c3e8e1a8cf36a38f15af045c66ef186e855f07e84a78f946238676f5a32cd2e37c201c0d95ffa16a2a718c2bd0a7653d41bfed2d29f615dce3ef82312ad5a5bf0bef404ec8a2c9617ee58e689b12eadfe8cbf6b4f755b80e6405ee2c0f78f48148b8d0d92e781d89dd65bb2fddcc51697dd7a0e108378256d5797d2b58e3faec98c1a0042627a32d3f961c82fbe41063392b45158458cd5cb6750e196e2fb02701a604efda87a23ae3cd07bcbe7e7ee1f580cb583aaec52435177f6375147dccd8f8ed1764c940312bb8b12595dbc7396e477bdc80704723e3b813ed86a09426a3f896dd57ac288c608a887678cc012acb92c9d7ca8cc0091177d5546ac9395145f8db28a26f8e6eb7d581dbcf6529b3ea4495e7524e006836b1d29690eaa7fe4198f13477413046745b43a9a1caf17e58b2b80eeaf4bc7d2668375fa56773afaf482e5222bbc0c26c17c6ec1ebb657789183ae6ef57a37e2602ea55d65c324b75991485c8f85094f193d19bb1c4a05668157d78c9cf0633b2282a6049026f14d58bbcbaa35a53f39af55e5e5445b211faf7f9340007d21d04e4b90811056fefdb160e14b2ad40203db0ac00e8a3c6288d186e3e6b478553bc60c883c4009626ef2a45525065c0b9886789d294ef7d81f63452525d57ef4ae5ad6ccd51e2751bb6eac6ed
private theorem goodA28 : regular A28 := by
  have value : product A27 blockA28 = A28 := by decide +kernel
  exact value ▸ verified sieve_sound blockA28 A27 goodA27 (by decide +kernel)

private def blockA29 : List (ℕ × ℕ) := [
  (8078669,3485040), (8123389,4701683), (8146867,2049263), (8171563,2737168), (8172607,6674026), (8173699,1370158),
  (8191259,7039856), (8197933,3959269), (8208803,3384389), (8275093,5070739), (8276899,1318047), (8277587,859295),
  (8283949,5361461), (8296973,2584966), (8298119,4219846), (8332403,2958809), (8352007,2803099), (8380877,2118896),
  (8398879,2484974), (8414453,3487142), (8458069,2517407), (8499653,522040), (8533853,359333), (8589797,2639664),
  (8607307,6215611), (8613229,1454181), (8614357,917712), (8614967,4267244), (8638247,6686997), (8639507,7306931),
  (8644477,7777204), (8655749,5903315), (8669317,4950513), (8676643,7633898), (8687299,5316590), (8692319,6085180),
  (8730797,2787921), (8737717,6403548), (8742463,840317), (8767579,7727111)]
private def A29 : ℕ := 0x165537f002f65e1092dce142d41082735d2549fd92378b51db78e052a76de952ed4f9a787695c263c1865aee2a009c1def9b43c0b0aa4a38ee29e1b18c13d710dcb03834e9615f526857fbb0c178d40acdd3e12ad21a0a7ad6d5a4429dbd432a555683bdf7bc03b0417e3b77b9cf960b651e4f753dd410cd5ad252ab8123e62562bfbf1e96172c876b0f1b52b7121caf3362958572bd3b985081d1de6521451313f222e3bfae5ca412789fbccade00404621c09d09b6150598aeac3fa9ca4bcf7fedbda9bffe7fca758522c0fcf70896f269159ba2cc404b01c0bad0dfc05233e5632b62326b139784edb76aa2bddbd6c64716f19890365caf535e26241d37a955fe6a7aea84fab9c39f4969db05f805bc102a6b48aa4c3ec1def5f8cf50220b14a75205502bbcaa805fb24dbddf9fcdc99a3d95ad5985c3be3ad8798d37d959567a8435667e7cb3221f63ee13e83939c0a1f90e417773f01f41fb2db5a869b1cf89138ac4dea07d3c77d2df31738826f7cda377b92b35a88d86d5c84ed9a8265b6408bf8e885e5d73660bb7231110c2df208c3b084a27cec1a651022dac91bab3505de9b9ac813863eb876ec1e689fdb4baf3d56c667be722e193f627cb7ab862d90e682110517accadef4804d57e5ac4eab5dd73b43d868151117552ba2b4db2abf70f744f1d5f8cc46f78f0004ff060690825ad162196d9e3125d90d879a4e2eb9137285723b172da8f547d703cffc9e03ea6f789f8a176c9fe9727baa03393ceaa01ffcfe47425f20cdeed8beb8c2ec20aef0b93acf8376790c77391f5e0c2bfa694783d18a8b5efa389dc938d9e38283f40e9506367c2be9f59dca4970fc3c332bca73a10bbeea41aac5a749b8ec21e0b6e246cfa3c24e38da1c5857f84cf11bc91c81116a32f67da4d8dfbfc7e72e386784ad76948911b6089d021f71f20f54f195c5c2f68d33214c3d0d867f98c6941fdd4b468a4ff3e1df410180915bdd68aaf01c1f88d30527b3836ae9c56382866b001f878051fddb2281107e37acdbdb76fe219d3351618c5a084a33563597746997ee5a051c5ffe6b44dbb1ba5ba1ddb9e4d20ac5fd8b791530a2ee68a0e1f653353b9b9a401fe18b0cbf59bf65291384474ffdec441d8bba7d4aac787ea7983d88bc5bf0f2b7c0e9a0a0b817958c3512e4a0cb3317e6c711a1544e4b6cac2bd5ac737da40c2ead82d926bb35d17fe2ac6dd3b40414bf2fd5e43cd655944fc5efbe3bea8d19334ecf216380f30f3e7dde123ce982f6db12f0ab06a02402592fc26e9f9a5c960f4063ab654812e4690e14ab535098c0ccc390696536fe269ed1728a34d68776c099d9b8abd6a1e5084ed5aa144c164e7f2f43e975e08121a7d0ad9e5f1c119464eddea9849f00ddb37ba30f8f0e5c0138965017e2568a8c7771e17f052df18c7b0c55728a136a80558f0b9b7c85fcbc57ef8bc4f6926a852477850d344926506946f7430b3c8f15f41f0f894e9a5b39a0f8b407ef7b72b6924caade734f102e23a28e8fc1af343fe5fc53ceacf4ee101ebe56cdfeb432d2e7966397d1d79ae7ea39240487df6b68efd166f2139fac8a73b0784c6fdb6b1c737f4c931a1543b991abc23a0cab31e135c974b8c3b8769f07e088817da93ca940cfe7bd04e5da6bdd77e864233efc2f6f00fe4ca24db2f1eaee8e68cd062491270167e1b1992a1bbd548d986b88075e9a6544261376d885adb766889f39fe25f9a7ad09197d47af71a423f340629e148b15b2e6d716ba59dbe984229fa899aa10d3465cdc19917228b4266ea77489be0bf9ad6bab22ee956350ddb572c5c8849649651dd90433d20a53c7c17898f9149219cdea2e3d53ea3d733bd8f311c33cde93072b0e7f104b292da1c1225df6f5e0969a81ac4afa11713e0cff135e1fdf531e4bfc799d78d066fd0de332dc6bddccc2915f56cf27fe4f436b0c1a5b00e3ac1f1078b3ab17550fb624fef25611ad82e023163c68e5bf309b02da297643fc3b1304f53ce8effe429b2ba0d1d48e97cd8902d27cee5bfc776d8c95941e2b8683e1a265a93d2ddb266650ac98f88ad68027d4b5eaeea403282ea1ec2e3b30444f18d3d9a5df4b038d67d7692340e9ef0f9846fcb4de658ac017cbd6e5963c9bb82b25314611d0895020e8a3667a2772dcb34c08623326f948111e9faa5617922fc9875dbe48a3fe4cf7997da20eb37156940925719b921aa492f0129439bc52624988a9beeff3a38d07f7e6f1260fea8ef0f49a096385585144b0c0d039513190e8fcc8613ac599069e3a54bcdfbf9297cda01f013b34c96e7794598409f0e75b78a39121e5a35850481323a199ae9ff77f3b6bafb817609527ed6d311a8c1192cd1d3c85b126ed9f5cc2f4f3b2b1655598da4d8be210bde93b4af840faf17a3dbad92610665fada0932a83092962027521b3f36d58204d5b0475824aff48e476df9a010beb615cc7e07e35491eb2c3710a3879a98a1f09bfb54a74950553dc63c7a011f67e7134ecc9cb2e19dff32a1838ad0aa6e21d92c4b2eca8de0bc7b058f5cc1282fe40dc3fd3577160641f066c2c654aa97ffc374e0eb1db14b5cb6c76fe1883a3fc6de88e4cdd85af9a6d8f783d7297dcd94ad5bf56895fc6550500aa30d0e885554ef1e83e59bf57294516f0be76701e393e876b0ec7083e76c373fd435c9ca231bc5d62e3c79fd3f280a596c6cc019ae114e2da4c1fe984d5d657b01e5a0c8ab6d959323cd0df1dd73485959c1c4fc0b293c7e24bea2c663f2148d95ba9b3220884125e49ebcbe8a4875c066ee020b503d7a5e61c5558e32353c8c273d9435fa55a3e77fd6a657602a71ebb02efa68de39c412c30a18bd417cacbf7ba54d6d10b2ea945802da2ea4d61982a39915c221546e43f82570e1d63c072a016321a250d8687d710afec4410ed0427c869f811497fe80629e430d29ef4e22734f0e620dd243a9a1b7d05260e4360c810bf4a24a758d67bfcb4d62d6e1225cd6433e01151f583106396dc2158a3d0a255f315c8bae09bb85d42b93174583eaa096be1d0b4a81e18d540c2febd911e0e11ca95b0b8a28533b01238aa14915eb44f36d44347339694ba67e938fe5609527397448a6c5c8c6b30cec73343c2212b92904f6f8ec92a812ccdae66a12dccb5683ce5613b1c3c62c39d0e4a7dbec61aa2e7cba2d0510510d7ed14f4045f851b84aa76333a1cd12ebffa94ad2f775bd1430cadb005cf59cf188faaafc01f39425509ef8087ceeeb21ac7e04bc87a19a6d54e3904e10fca69ec56c4377323cfc55660535953740e265228a5b4be049d82c9cb5be1c60f9df5e6980e37f040c89e84dd868a968f0decbe7b9ca87bc898f37e25bb9d66ac2947df3a72176975109374ebe39824f6ee0b8b86b7ef0865aa6d71f34dbb27016e9faa4da2d98be2f601e8c229b25c430c1aba09ccf8242afd8afdcb8042a06f22e2d17c7641e5d1641b5b3efe84b22970569b975c6eec4455d7737482424642bf9d53542deb5ffc83ef1c0094224de73cee431d57a1f166dfcecd7d9de8aa771e1f3937dfd40a31cd51de122724402d9f9506d2229988dc98dd3cb32534749adac025727238fb861dee11b8fb5d53686d53b772ea07db82eb8806dadbcc1b68c8d53d9ee0a9ed90e484b09a68736331a83cac763f437c236cee424b7eb0ee52ad5c39efbcfbc399cf15fdc7cd1660bb4c942c5095cf1dd83b0039233b5afba0aba2bb2f0b76ec7327883de1d8ac5cd0cc09004b7c6de3155acd0e3de20ece44841bf6848dd2369c9e69d549f91fc12a0bcd649a88eb93c730df3cb1a27e6cb170f1224a6a6041ca9ecdfc238ae82a8dab9e0bf3287a5445f3125376e3e25efcfd23b1567c138d65fa3fab1c368004d160d7ff9d1ce9c854613eb45382bb8ac63a1dda7e5fda44f5cb77f31e84da81372cd2a7195c09409b2352c0c0ddccd2e858a0619283f3e8f5393580c7121a35d286646598a1868c98acfc44f119f1ee12c84e0a8e88581187d7ad701022490423d3c1a46c06b6b824c4ae412f721acf92295aa036607cc95a41b916698ed28b4aaf62fc4084bc311e07d38d980ab4a4b77b67a0eb81783d2ea9f771d141edce05398a36c311b2bbef613bccdbac05dd9fba25d3625ee2f10b8781e70576f146d2542f795539b426bb024feb54a6cbd75ec7f941fc519cb9c3f605e6263ed587f450c65a7874c591a2adeda84e46a4c027e839277d40c5264f692a371d7fb
private theorem goodA29 : regular A29 := by
  have value : product A28 blockA29 = A29 := by decide +kernel
  exact value ▸ verified sieve_sound blockA29 A28 goodA28 (by decide +kernel)

private def blockA30 : List (ℕ × ℕ) := [
  (8801269,4245013), (8812949,7747868), (8868173,4520597), (8874659,6560768), (8922877,4887676), (8956643,3275998),
  (8982143,4464308), (9020029,1684986), (9029543,8182544), (9033467,2889446), (9045299,2069904), (9046987,7974685),
  (9057959,7203319), (9060703,5724420), (9066469,9003267), (9068597,553634), (9073499,5328661), (9074189,2701720),
  (9079253,1078720), (9079387,6607502), (9086533,1760399), (9087203,5334775), (9094373,6779477), (9125143,6713193),
  (9134903,2302622), (9137087,947488), (9144493,8464040), (9152557,45751), (9160103,6929562), (9173347,5843077),
  (9213923,8233196), (9220247,4546144), (9233459,5765519), (9238919,8470504), (9242053,2885201), (9247583,3498647),
  (9253483,7492063), (9269959,3553907), (9290077,8189653), (9290893,5755837)]
private def A30 : ℕ := 0x231a3e9512054b22a12fba9ce3abfce34dd86a2772e686102f878f58e8723d1fb757dbf898b257955d7be33685398e74004c9e641d5bd33f033b54602bbc251ec0c1c4771bdd3751eea076b4a85c4e9e7e74c4012acd65400352f5db931cba8a1541f23cbd5014eb9f5841008cac5132bbd0f2c0101d2243fa692661a9679539950c47b42afe925fd859dfab77a50bf9a11858414b90c27f1d072090bbb439b648d21e16ebe28aee91219e3b2c84c6ea98629f29a573c4f33d207a305b363cb86c11d2318c9b3ee6d7f50a62d255e46cd4e3019a113f408c96ee336f9d7bd2686c390d91bb83819f60548db44a7bc41252e943740a514e8567dd7f61f2e821f6c69028271c2347f8395009d45bd22274ae1d8a73b6148603532064b539869ad69d52bbfe3635597537240a066bdd698db8836abb8bb47175a3ffce228fb06ef260d532c8dd730005db3a277e988d7b20eb3e72c805d472f7de9be69ef806c7fb3ede2c584c5e185f558033bfff990ae6fd509d8b5cee658a12c9d768b97a166937dae9cc4f01eb8ef0ad42d79d27e562445dd9d278b7768225b9daffc73a72026528fec921668dab0a019bf0b76c4ef9d1c68f3736998d6742c9e205c49212bb6991c21941870120069e1bf418317cbe8cff0092776c8b2e6f0cd324d2d2790ed40ea0c5e3f8449b7558447660242bde35fcd56e3f7c4bb749368fba3ee58186119c12b1ca0f9057fc970aa175cc7fec2a0e08e7e5934cae53b428880747f00d28e199d6863f776b5ca9e3201bd02ccb5ac2a4c0a1b86e6bb9f16ad9ab26e652c7fd335182e48bae226730e1fb4977124e005988d1bf0e54885ac7dea2c0b766e307206b68180fe9556bc751f15e0289c23afe8ef34ab25c56e8f8608ed5a2801d285f707182365fff29cf9043569003846b789ad2551b4b46deddfb8246e5cdda0a1c7f158dff68410217e5f83b52f14993b1cd319cf24e67daded023e35152491d8db892c6942720ad09eb9348a223221efae392b88228607f88021ca961fe833529f4aa807a78ca553ed3f12b96fdc61be7aad0ba51ba99160128d0cb3555e008f662d4475fe202b5201eac5a8762ad319bf0dc5183f8a20b43e7fddf8c6d88d93cb26f15207b5ea152977dfc03a9de36a929f144ac228b14a6cf3024fa37373f73e4ec65b678a7e1f7a7ccfaea70c76d475371db99ce916934b4304649080a41396fc230251e694ce6cd768c5b2e948d383080c70451fbb606ca2a7d98593c4a9783bccb209d4002eeaab9fb5867ecfb4c6a88dda340046da4a571b64dbe542406eabe6c0a945eb7c9916cbb9290bffcad2ef3829e87cbd9156f2435dc1341c5b241b0f726f8cf91bfeea81f69ff2a3448e503c82a84eb7f85a35a729c861157e5f643f87813b3873d71bea901279364b40feaa552bd399fe7ce42063f840602c2205e46ea85b8d6278171aafe82995f351b4a8f754ea9d821b9b9b96cf378a6b13e75a8ca86e2df95421a871f25f237e9d6744d9df5534b610c322c0420ea832c570c272e74b02ff31c10ac6202ba319830ed0451507542e8a541c4013d6fd2f11f0f0da95299e51d8ed4fdf1a7eff00704e21ba5bbce6ec1038e5a7f9698e5ca9d588963ebbcad1a13ef57d7bf0deaef432e5bf79adc92d780f6f28baf56b2fa2744e40bf2a664b3ef3152c351579c89549fc75a50934ace355b2d06377d9ffba854fdbfebb102cf3e279393bd8666607ca7699dde9c7bbee94cd97bcf14ac4dc4a883ad121664dc013e73d48c8d82552ab73e84541af2ae24a212f7bbff3ad521fde2f03d9b73b0dbebebf066c63b9055424266fba494d63a2704b093a97bc65586d7ee872a7d7320b1e02302ccf19fff47a700eadfedbc7360649fda4e4706ee43163fcbdb8430f898d9854fbbf448ed32cbf2a01973fdbcad9b562cd605f2765973e91940eb5d12479dea4436c89ce13d3876738487b87ad7279721d908744cba91d0f98b6cb67e336be4468e77d4e210efd8387345f562847a0bb8d0088e4dbf1e0f0ba603a3ae869c48f99027bf3bfe08b0843a78d4c146fcd8e2fcba99a409ba5f585283115cb12a5e5e198256b9e370d7bab9a51d7b0fe9e95e1f7ac3cc35c0d360f453bb1204fd3aa15331d4a22b4153a653611d4cae9409e15f22e063ab9b5ee135493627ecf88562e300b962ee1f5c6abb1bcaea6c96dec60d43c6b71edf245473162d0798bec3c29b33c54cf2baa6da659811eb59f71042232453ce702c46950a50ec5591c85d188867b8d26521137398c46cb641fb97db1cdd56694c34a3044e61ed00a8857d7c12ff564109d54c4d66028c7571d3ff88bf3eed2641ebc27a08b8389d6fd5ab4070131daa614a1c881810001b4c008fc6ed74a8ac41867bfebc0befab34780ec83b7f49cc8e83b5a1b756375030be9682387f764e37d63c32926fdd06ac372b887fea5c710240786748d5ff5552b1953d1936d6cefb55f36dda1972565665594fe7565ad129fcee1b4bb83fa3f116509c5cf3a9c89be08018868667fdd9bdbcbce65d7b1be4751258487d94a40c27f63945c1571dacca50aed0be750fae621192df3ee5fdba87bafa6e719937f837d05fe1765428829c0644c6271e832c07b2ba99e98ec821885de7add22faf953a3a30c4fc1a6ec683127f1d41e7b947099bc4de8665d9ed4340c2885ebc68c322e02a32ba3a84ae2225cdf215705631392d924e2821df306fbb3a96343bdef3be8d2c52d659b6d76fb69327fa34a625763a0690bdd59f12f27e222ddebd5e0bb185412303199f5001cb1a69a99a3a921e4fc9819b6ffa35d263dc1ab00661e9c39ef457aedfb28756466239caa4e6e0a01d700248274ea0340f4be7bdb0c596748eb6fd0dca822ef5726a4732249145d57eb141f16f9f1224f9c89ac43c445979b58f2c96bdf3ea955a798fe03cd93ac2c15897ae3371554ff9c67a12b1f2403cb63593f8806918c3ac1fcbcb8b6447d7ce489bd88bbbd9184463f9379e3fc7d3a6bbf92d560190fecb140ae0ec97d1d29a341ec500c5ffa976db53d9ad6587f0357aaca369adef7c3a87b70338a56b4e3467dda1db96dea635cabeec870aba4b4a727025821ce58c0e4669ea49e9239607af784a464f6048b5e5b46506237d4ca81dd7231e94e6cc0b27e491ede2be09fa267bc561d9ec35453981b0cfbeea8f9d3c1de7c97cf04f0d426a8bba346aedce102f69b4d01b4dc4d8ad44bc7d2f98f58d2d1ddf8b9885f6c618cc59b67c99d87b6d078c26193890fa44e867b448ca80e3773f61a57e417e8abe30f170dcd718e191ff2f0b4940f936744ba007fac2fc8af18f2ff9aa3a9a3fab97233174e2a1b85dbfeaa9b2b91cb0da3b6c43ac73b45fb938abd17d250a6edc7d62df3a01e0f613c85472be08b1b080b5805ba1eeb583869a9e815651f5ddee012a6191a970e717edcd501d989b2616ff92d3b905a364d55b20c2efa9eb94fc51d6057f93242ac64759afbfbcc3a9a6bada01e8cbacf9d955bfba4939ca9b4a8b3792c69e4b7a94e62013c438e2f22e4247379c9ead3cd34b69ad208717d8734732b070eb2bfd678a97af6f8561a82e3a70272ae827a521b6607dd0d6ab9ab7c734475e276e6b205f40d9978550ad285cdb5c6efbfcc48666fdb6a36a3439b0afba8cfce31d2ff444bf72f30beb9c447c0fbf58a7d774b42affa7d8295b13f3a43940e751cb58b99751fa392ca0088aaa89bf1aeb4f5b5c8cff8525302769e25a66c3fddf2f2886b70c527c60bdf5ef622ccf4b085616909fa9dbef09bec52a5ec60556dc8fb2e7160ad1b9650fdfd1f0076246df0536688160fcda9eff2aefec42e29cb8ef20211d31b7a3ce2541c9c405c4f5d6c61c53a131f3225b132ba8de3288dde019c6b42c401a744851dd0b1da352bff5e642799bec7b465f6f1556cb3d0ec14869319084bd8aed0c6b3b4f80e872613eec327322bd3bbd872e1a5e1c9858e68cc5c59cda2d7a8c99ac5aa4530bb4bfefe2f281a3d49b2324d0223c9482ed0636d7d0e7532ba59ab79fd23139957fb00a2b1eb51ee342450c354701be151df2738453a6caefe2967b30f681f5ff0da1b25ebb7fed0d8580ddf389ba2083c0b40e47ca1e3dd9ef3a6206bc3f6d55812481f0f97838e944eadfa116d8556ba881a1c1f9dd0d6df11bedba042a09d973f9e3182d59dd3be2e71b760503c8df565486ad71bbed0dfefd0ddcb23d18f86c09219a03b75bfe33fd6a4ff81d4bd3cc9efd9479b5006bddb87012ec16f5654e9177da6d66af86f9c8a71b134fdb5471e668a1ca0619e93c1e256b0a01df33acb0509378d81e5cbb3892a069a5d09ee96f15243c74e225a43970290dd9e9419dca1b791347749edd12b70d5afd92bb68ca682aeca3bd44c1099171463
private theorem goodA30 : regular A30 := by
  have value : product A29 blockA30 = A30 := by decide +kernel
  exact value ▸ verified sieve_sound blockA30 A29 goodA29 (by decide +kernel)

private def blockA31 : List (ℕ × ℕ) := [
  (9292453,183731), (9295079,6350785), (9310877,893646), (9335779,6559253), (9344077,8972546), (9344327,8129118),
  (9350293,3511276), (9361003,7632579), (9364837,2664649), (9374747,975944), (9384797,5573519), (9401947,582590),
  (9411587,9157896), (9413167,1269304), (9413483,3517964), (9419143,5049398), (9432653,6079082), (9454043,9338802),
  (9462413,8714537), (9497669,2916232), (9501109,4615186), (9512023,7483368), (9512549,1588438), (9551677,5790817),
  (9559379,9075307), (9583447,6906080), (9594709,2794471), (9596803,3236934), (9611843,5404022), (9621853,5139469),
  (9670747,3642745), (9679799,6540940), (9732157,2835923), (9732179,2800886), (9734299,7070822), (9742903,7165846),
  (9785159,6394576), (9816029,4800064), (9824803,3064099), (9830213,1155595)]
private def A31 : ℕ := 0x15a2176abb46338843a24ed7d7de6f5efc06669b90b357db0787e8cf7db14b83cb889fa92eca3923d6d32c324a009aabde4ead972c01c8341cff376134f1492fdc394ff79b783363c4df5d012488de83e2485ed0ab34ea5b9cb98c6d1617240d9ab3706324896ecd193b4129f57bb847b1147d9914bd890b1353aff4f075902a0a26ea90026fb3d6479fc1c585a9a9c460774aa0cf426dbdbffa2468dd36b5d801720791a1c6592dcbef6cfd14f7bb3dbf2a64e07b94d3ecb40c159266e7d0a2ef8a5251aebdb76d17b8fc5a4865bd529547c9c40004676ae8990e759b086f611a85b7e28505433c8b770a6dd2a463e249ad0875b74d3c57adcb21aed7a55ebae429b3f980bae57546421dc49b307df02fa5b942e8b7c8226765599ace10d7f723371fee00e6f6781d2437e857c2345fd6401d05800d19d015138bbd67a021efc59f45fa4007fb830cb7fb5873a7c215349a68078fb24f3b7890f5086dcf20409aa084bf072f2ce0510c3eac93e77b04d032d085f1cc49ac8ef18c624149f0ad4c56f0ff64774b9aa1badcef28c6cd9f8dbddcced70c081673d50255d3e2849b714ca803151970de55726f61e13a55d65491c8edbe5ed59ac1fbce59c344aa2261a6eca2a38968d095886d8c17cc51cf6562fd67ac76df9da78c0c1a262d3c7970a69be79d5dec0f8e23a1f15ee7ebe3a34c314cb6992891cfd6aae07270b11f6caaf19642db65a60d4f18e97062d9dfb42973ee6ae9b81c611107e4f3bd4ff1f3e9afbf875b4d2d5d9e0f2fc6c3277152087da7f1c8629a71a23a8072f856b1908f6fa27626d37aedb354df50bcb8f5bcadc46bf9d07fa83e0d5cbcb329d72f2cd02ba803b13f42ad2b38719dc9ccb69893f3a79458d65e481089a71ce2e3661926f3d2757937a58b7003669598c449c5b5c03f9f9f760d41ee93756a0d89d8a5b8837a2495c5824ef6128a2712074e5fbbd399d4f68d681597e013459150172fd59b3dca7abceeeeec7292c596e37e386dc6939f199b4d38172f7b90b6ba0cefdb54f68e2e73606a67709acacb3fd38fcf2430cc28fa199db91e9e8679f71d71479a25133011a6c4ceb5980ead9601097a61ee2a1b8566dbb4b1c4ae88715357f55f3d10d289d8ad91e8356c9e0dbd815cd227f0f36c5b0d287028da5fb439f86bc58db3e34aef04ae50563120f9781f914bd6c0c37e62ca7f2cecdea37041812ea817b0ee53e3b22c0946fe125fb992a845aa0fecb8ec607ef4adcfe6e6cbadf62cb34f5b8293ddcb879c61f99b9777572e57aaa016d4438e81d6169643c417c18586491c72498d6feb21ebbc80b6aaa8c6b13ae9eb8c32dab24cad24759cd16dae417af0a1c6fac1cd2288be001eaefbbabcdeca5be3dbb8926c658d5fad5a227c203a87a91396a302900b659c23887e23d81670fda54e6287d9ae2f395357c9684e78e4f9c6a0a213ee16eb0160b392184c141ca5b00cfa76abcc6c32817b34d293f2fb0a6c03641021882402532ebe8782c167433854c60ed4f05dc6f2495b38b8bc4516eed3354e4194e54ac9147eeb825e8db4eb87d9d08db7fbc8a3a2a166dbf7c52d4f267745f17dc43591e29e94d399a0bd5cfa73402b4bf822fa0de13f7c73addcf34784143115daab9b3b367125a0d4196847d0c2505d49319628ee88ef3909be08103261aa985aaace26c0c369bd678bfb96a067c640481abb0eea442924ce45d5bc62be9e14a325bda7b07889ee248963767cd0dc9d661ffe87dd15429af2abad5b35feab594582cdd33abd5c7feb8edb39c7fc73a8cc954d7025bd30438c92a2c97796d6f02d5f8a4d269de2e8bc4588919fc54df598c542ad60f9449cee62118abe522f3c5fa342b12f295c6af1953a6975b0e8e2c48d89a582f3e79446b618d9c323b8eedf3a377bc9f03ccd0f6fcb3e349b8838fa575cbeb7965c62e359be60a21b760fe93c65b27aa27fe889b5fa107c157e5f5d62fa8215206916ee493b182444a90bcd56db688dd92c781d49a561cee64178fdc0a2fa401ca4220e57e4a9a3492b82a4724bc3b8c3ab79b452d0ae2c16c472d96695bf628aecd67bb4e1898b6bf8f3105bb0aafe4a29f8a4082695f001c4bbf012286f4dcfd084c650a1d3c866632d05adc81c221049fb66d41c93769f6fa7d66a9bd5c927fdaecc491e79bd9a9d7d08eb1da2f6db89999d74fecca04fa7744cf7b35de7330befb8e4a4d5de9444ee0a1cf804169001d11d0e6614cb2b9c23d6cdde12633679a4041d80e29667646464e9c9f2348acaccaa571c25ce69c9af0a9a702c06303046fe00ac884c4514d5413a9a51ab53ee6befb4aaceef27c107eaf457f3acea7aafa03081ff2055e8101a456863d467b746a2ace1c1372ba8216ca691d444b2672f92faacd9cb544671d210b47fcbc6cfc8f6e04d6eaf26e43c31cc198c91ca76034c734e9d25b97559912d74e6b89fae294211e6e04fffb371931f381f93cedc584d911ecd6a352e2837a6416be28079481506b2074268d2df45afa4c1a0d2b31738f708c6484a79f61b6447408980fe130c223e476a2b95a8e02d21b13a7895ffb38a2ef2311c6d1f9565fbafac75954e69862b70c5ce8fdfb99243f4acbb395850b9cf4c82c17c1a864814162c3c9641b68feedb6d9f97dc426cbc6f76b94a6a1b46053d930e591bbba26ec64472d3d7fdd03cbc13a4a98dadabd38956ea2217f5921a61c0478ceb283ea10b882eeeec77d11fffe0c2560cf98b06967ff8fb44da264db54c36f7102c1467df9552d698246cec79d0238d6bbe5c741380fb80483990e25ccbeddd961a43de22a79bb749b33b4d1fb1ebe182c2d264e12ffcabff78466f9036ec25ae5cdc17a6ab9b3207f163ec2f530af6fcf3eef6144e85d979f012a3d9550bb40e6d93e51107129b6b31095f2d2259a84ec8fece7c8b3bf7ecaddbeb69fd7ee824cc24e590227092b9dcb290558de655f5d996be5e883a9122af5589639841efab01589f386c47271045dd42ad97ba55ca25ecbe516d7233caa732af58b885e794c47fae8d9938bdffc65eea36313f1e9f8eb3e8f8cab6136bb6d1f4b3dd7247bd3e2341168fe40ea7852333738430dc201283c8c0b9374784462c111d8d7bb51c35b30139ed3b93db97ff4806faedb49d39cfb2b8f727ae36cbefbe47e17806dbe73149323ac690c72d6d0b15e084d7184e488d695453c363297bbe841510a961da65e118e91447bf6254e8897f015dccfcecb32b8d91fd36f317749f7d1e781b9890da5f779ae2c9dd2316f9f0afd2b4da00517d49ef5593db05f3893af2cf8787ca140f7ff5c05ed38fae514b530a793b7aeda647845198a529e25f053fe6faf94a14c166bb990e7c382b0a96a17dbdf0c3648a3e8a8dcea1bf957168bade3d3039d653dc26d0d7c7c44138331bfac1a13e9fc40776fe1b4db116a2c4f7f613d92ff0f3c4cb37865fbcca0e122f2c8ffed7da3f46330d4ec01d7485aa2617107c83cadb81d1122ebedb30462758606e417f66667049e8f53ba41e48d6f0a7d4440e7ccd192b8cfa70ea9095e816aac65193c9b2913295afc576d3d5fb8da32c29cf2d6c03815dee6d188eb195f77eb9122efdd753e1c91ffa1792c6993f23894fcaf1d9b794b0be78a3d0536a7818cda782e8271664b607c5374d12232004b9e9fc818cd00a85546c2a88e4cb04c9b93e787ac34523ab37505a2ca569963180b9c0781f9c4f3e881535135e87c3caab4ee2e539b9e0c77da934fcabfeef47d065c1b5e03b09cee412c261a6a193bb347403347b30910c3dcf82c3732676c1337a7b1e893ad882848faa601847dc857b2cd91b609db1581de1790f45bbf8065c28c71dfa1e1f358cb864c1f26eb1ee0e084c485895d3a4edf423ff575579539eae3922661b015b1e5fd9cdc66732b15959f9abdc1b0f4e664b71e4f0d1bea9a210af715d81182f94e669e3740dd0a9c3baeac75b8ac8da0bc3d19ae9a4223f23e5e4ca240437080522abd48de97ccbffc8edf59dba1b16e7bad594e5d8a3f49e61f4deef7f68c25631b903ca473a7ce89495e143cc106cf403f2a3ed627941573be1aee5006716b42bf4e51d7d3cff05e39970a74fb2b4c473e1173f74d8b185ec1c8aabbe5124c28b4bebc090ede33952aead5cd6c4ed9f3a5ff107d5eefb61dfec2294d15ae7800ed6dc8f7d35dbcfa43b6c2c8e8e0c5b33ef3540e5a4c14b634cd4ecb22d416edf05d27b875f40cf9e7796d39292e34c937cbf49a5903e8fb56efe4eb95d25a92ea0d825e2a0d0719d7780c2e56cbdfbdcfb31f3bd26b296884ec9ea7bb7fbef73af84c0d09adab5277ab80ef179209cc2398adf661fdbdf3ed8bd857e64e4e5d2f044b1416c958b44ba69573e063109c595d68a3a43d5b4abf8ee886267566404c176567e11cfbad5917fc4455112a97e678d727aaa6218e80a3b1a94e9a0ecf5053be80122a242625d112498abb02fe4d4e4f03d09ac86def3e5b800d13c7cb46a9d64de7ff5767bb3443abecde6d166d5ed90bda3e5a623ae681200d2d2e4e6e0d021cecef1a9fa601194e0502adceb8943f334cc8a9
private theorem goodA31 : regular A31 := by
  have value : product A30 blockA31 = A31 := by decide +kernel
  exact value ▸ verified sieve_sound blockA31 A30 goodA30 (by decide +kernel)

private def blockA32 : List (ℕ × ℕ) := [
  (9852077,6005437), (9852277,6770887), (9861109,494564), (9908629,4392397), (9908887,2343895), (9917387,2985527),
  (9924587,9012377), (9940757,5235551), (9940813,5566877), (9950363,3181577), (9974803,8646737), (9978347,4238682),
  (9999053,3287781)]
def A : ℕ := 0x60217212fd1d2a44207bf94d0895f15a46ef1351d277ad812ef296578189c8669957216f7bdde97020a8f341b383c023f644636287dee0679c2c9629d4720948728e8bf924b3c35c962b7852069a9704f1b0e543b910373f3f29bcd0506f0c2b7459fde4d0baa272690568b4c901c3430cb92ea1c45e7585e4b402eb839107175fe6dbc3d104842b7328f7e7f1250d4e352c6f36c9d571967a07e092d9ce497a62f5f537cababca1d734a9b9da287c8fb5ff767e82c478a17cf5800721fbcda5947406ba257fe5e05334d1ca26f5019228aad98416e2d26b0346d245a86cd293c367043b1938a3b33e8bd1aab183d94173cd46d409f7a538e03074b1298b068da011ba82401bf9d58e21c64cf3c24240c79ceb09d2d35c8a80e4ccc82548a05d2700c46c0bd3ad73e7e569c2661aef91237866cb7b0be1dd6bbd9550492a842d01ede5bfab15946350eb7c0175b0e1004ac43d9c8936f1d41ec9f30307f3b7270c27bcc24710d598d1bd87c08c351a293899fd9c9a421414f023a22db0e7d50e2e551eed8cd870da8a3d85a7f12e9d9a5afc22304f3e3077075c2cef6d22346e3f93b5ddd5244025db64fb9f5eefc6b9bcc9610f1a4b68237f465be35925b8db338542e444ea69a30a9f118751ef263bc788a467e29be66d0a90b95234f1935a9bd6bfee543daedb01951d7fe16ceba6e37a17b94078e0f6f63403e1dfad60f57e2dbbbaaba942e5b2bada0998b630f58d6210c563e5bad2da6127f06ae6ed61a405df61ae3fc499580de9c111950859f8356b1790a8f1653b5eb7092b7045de71d6ad1dfab32e071c1879d43d70dcb233bee8862dd50d035be10b5d3311c345d00a4fef48e912abba9ce4e043cb1d3d7e062b757ec9f2c62fb77d81410c71a520d9a7f83ddb615237f9b7e4cd1666a33e6c2ca2a99f382afe9511d24ea5d4cec894091eb8d1511b1009ce08deb70aa1cce590e23d164be1675aff5395df61b2a655e30efce38740e7b42e9eac857f8c94542ea0632a56f7c88028949c270f5302bf4087e7deffaa4c97be94912e9113bff46b46d9b89821d7d74f20c01e98c6fb6152d18a056dfa4e1b15ef6e512fcfefacdce981ec24c301cf4bb0af5915cd286bd223295480df8ce5a1b7cb0954d11e8c8b7e3771c55904d33efc415f1f04267ade64ab9db4bf9c4b13c5989e4510b731c6f2effb0af0dc2915f4b0a34de54770e329d6f9f31cca73c4dbe0c8690965cfc7e7d7620d1a87d62ea5f3c7f7ba966303958cceb32f202d20dea2a17e7de06499d78bdf83c0cb27dbb503fd402e6e927b56d74dd5a0bce32ba8c903b18c33fada3c35ded000fbf59961f45b7b7af5f9da099732e1e3e5a12edd27ada748ea66e42321a164d71f91992cd8d62acdf9c54efc9d4f5450b6d32b2a884468a20a48ab0350e75d171b247f12f38836eea23f835871f944548f66ceb9752fb865b245d4bca3b5f8eb2fb003ecf77226ebf42ed06a367140bab1ecb593811fcc0c66241706c541acda2339d7f550f34dcbe1ac84d6f438df40e9b14159d94f2a0108fdf9ba1b13969e097b2fdcc4377d73e493eae9dbbab4ca2eda0dc9b48f1744d84087032cf35747919456d67c97205ce25e7f1ecceb7ed15f7947f1864634a0f910934ad320ba638cd51837f2688ff1cec7cf0d9783707cd17f18938b7df2234f3c738acacd9c553fa32f0e3b35b83f58e95c2aca65dcb8f4d9b5dcfe7f156eb8b1be036a4c055aa0bb617e4b036c90d65c6b0a7d2d0873e4c63b35ebe4c0a319a9850a88cdc901de976b759a0e98a588fc62d54d62a42456ee5a32a1d2623371f5b2c762af8c19ab54f997e5e864cf014ab79cad48beb55528a45078b7f99fdd0c49644ee7a1581137c3b58a7a574c68ad21a646b5a25b801eca3f7d1e5f803be2e81f3855d69c9bc92feb70f2dff7580a6d722f9bc7b4caf4495e4e179156e85d4e616dd8f68121993f340ec8d598982010e9af9267eff26d4de731c11af36760f8cfaac6a3ea09f46b9363028179d736f22c924030dff469735aca3bebf541bcaf1adc3c6f85317f916635f2a94947709eb8f76cbf853d2339eb53fd2e79ced572d1466d4594712208a659155627df895a24bed054fe4eaf071139f57ade0ff273aef6f14f10134585f3ae0aa7920c9692de8b4ed43d187dfe66c6960bc977ffbcd2ac1ee5e2cf3e5a4afa186e96a8c597c4e9d52f1c0a5e09c1ce49170c47fb09f3dab7c9883cefdd08ee669af8401c50283901afedc75c872a4b9fb5b8900c84234c47a89f173920fa92779ba43f07678fb4dbe6603674916e03fe93e7abc2592da375157406709c22807c046d7c92f1ea37673f4697bced00340e2532a08cb6d4298a8d72c67605d07d2b6ce9b526601aba45d78b69fdcae37c11bca376a1fe4ee2bc2411ea206ca1d7b86b42064a7f684b2de65ecf1e1277a24bffd4d86ff800fb05eb04c3ae5844be7c886ccf873542a66394292648d0c1577144c9ec9b1715ca47cec0e26ca127f4575c0884547e3a5f75b053b21011b414afe7813d0dbede0093d7991002ad98f46f20156cfe0d7ab34f538e0dbac8b3fa1d9dda917a787f04f9fd74bd6384f95df06c635c487be7decfcb86920488c49511b3a95433aab6d1c4072f31f2b935c55d460d0f56447a8ab38b0493cc3e0d76c558a901c4dd73e70cd88af06f092168264ab52c15c7698bc55aa595236d07e24e64b79219f60d53c5bfded4d34bce453db566921d088a382f7a03294073f99e2e915ea9a65273a87f45e2227f986f4ebb58ef77046324b30a6ce3d934b61964d5fa728ad10423d193ad18c847f1b78bb0674032f7a26ab230c684644ceaa61b1545b6502728af8c51bd5c621029f9844b8d221d35242c58d1073d7f6e76dccd80a73fb793a1532f7f43fea41e6a808d752b227a01d49c630ed1f96d3293cd23e1e59f6d7fbd442875c32c724573120352191eaba6e2f9b7a1db03a4f7eaa587cdaed937f79c4d21068a3fcf02ae20b1824a0f110eb97409e307d0269cb9021361f22d04d5f88f52eb15da7941d079ef373dea07bb66def19e79fd9d568613125e516c45a78fb6f4a532213f98d3c7a4175fb5fd22c247ad94e37fd2995616563879afb23a954878d259591afa4de16a14dc4f5670487e434fc1703de9992ac2e73ea66035c3ac28dc80ff1360160f70e9f9a1dbd4e533356381b2bb079b21260f812b0cdce8c42098682a32680c0160bd6b2da5538c0c1e7403a68bdacc285011a0f35990c9482401a74b1e77b4bd8185f39a3369cb70cfa58d0af186b03508aada1edeb0cea3a6a79fca56b434fc149dbeed8d1e2d2cda257067d2d8ceb8266a7b38dde0d2e9b41be7f0de0118fc93128bbb44360663a313a1e08dac84f87f98804f6edae7c26326555ae062814b50dc86fd9d5a7e660d83ad958ca9ebb2673e5b80b416109af21a391b2d1d7e4d6cb8948d0f399c00571d6d78be447d69dd08ac37a69468f61c4ccbe95c8bddd1f4c8ec154b30d3a1f2ebc810af47101ce76ace942f953c8c15736705344c6a7a29fb06d759f217d611d972023f5a32f9a8beca6e37e4fadab401414e7ec23d4e010678761697cd0979cf59f0009cbf81bcd3b4ea0b1b7a2c3cc72b28eb5580be7bb7514cd81e4ea8ef5413076097059b8f9c57b10e140f61e9cfa3dc24429e57ee2f06afcfb0a0e09e06dd827f318f7c215bf232085a061b735ca3a5100ce6e2cd7809b1291e52c3fa02fb30a9e35c974dd0bb0c3f3b61f4d68e25b79c37983ea05589bbe0afaf5e11282d9e4cf7a9ad2a46edf0963d3c20310517dfdc06e23b79a8fff0ad4dd2cbba3ce65c1c9969eb2362b25295a31c9328638f7c37e311e38a6ad3edd7cd0783f2c362d8b6b47d2c7e2abb1f9df37d91fff1d4c7aabb55eafafe754ca160b8475478768c3dd66605f5ded0f1d773797aa0f01c072b48a622510f1961a4bcd2003b93ebfefe5cef11093e3de4fd4f613fe8ed8224a11b3dbe0b7cc8e9b5104e5c5ca811bc8061b6518244fbc6074918def800238e5243aa670ff2350abfd5b0e444c180c3ab5959ce347ac0e534a61adc7edf14445b1b194e0246d4f066782b82102e317f41e458653b77d14993e3c6f1452a46edac14b5ac13241be6b05bcfc5a71f5bb9e8a60a7c1bd20524cdc58a647f302aab39627b0d26db08979d15eaeb760b424aaa541fa523659ae8a5c0476dffe6db98c2e053092a010de57bdb338ef44bb883408d15fac6a2f45cab6e1290b10ffce6fb75a733d6f2582e4fe64935cecb99e45697c027f695701f2516af37a814a29d57fea8c00687292641b8c47551d1ba10e31742b0dbdc933b93f9fed28bdb38c1ce44f01d045592b187b946e804ff33b760b8e865e40e20fbd6d29cebbf6f3bf3cede73d0d34f1aaa6aef2911d4211dd3df1a57bd6cb25f413990e00aa6ed87ef2d2698abdbaff3f0068a5e40bb9c32130bb28f77c1b6cf64e46856e57946fd058f96e90a04f3a90c33a9b1fd2456b79198c62ca52ae1de56defef6c15cee2730f864bbc70a653c0ff3d7728d04763df49dcff72f5e36a63209eb644de801de49d156b8bd073db0f95dcaf7f4e26f142ef4cc96a3964b607e2c31
theorem goodA : regular A := by
  have value : product A31 blockA32 = A := by decide +kernel
  exact value ▸ verified sieve_sound blockA32 A31 goodA31 (by decide +kernel)

private def blockB0 : List (ℕ × ℕ) := [
  (5,0), (11,0), (23,0), (47,0), (461,332), (941,702),
  (1013,485), (2027,1947), (2069,1406), (2531,681), (4139,3411), (5171,2051),
  (9221,7844), (10343,9381), (18443,15505), (20261,2840), (36887,16844), (41381,12347),
  (82763,11269), (82781,5918), (86573,74078), (89189,31352), (103421,5140), (103511,18110),
  (106031,4611), (111431,66469), (165527,34254), (216431,78496), (222863,158365), (232853,215861),
  (233267,79846), (237821,81293), (381077,132304), (405221,233676), (442271,70795), (455093,34396),
  (455291,229856), (476111,137545), (512579,208047), (810443,712484)]
private def B0 : ℕ := 0x28580f53eb8c7a447c3d835480f1cdc5ab0eb5cb3bb186acd089cc66027fa28b75a9aebada58b6255f7ac72293523a7f2cd53221f2a6c975d729a71f8be8d61393098faec37962b9f
private theorem goodB0 : regular B0 := by
  have value : product 1 blockB0 = B0 := by decide +kernel
  exact value ▸ verified sieve_sound blockB0 1 regular_one (by decide +kernel)

private def blockB1 : List (ℕ × ℕ) := [
  (811493,441795), (910583,545621), (951557,152430), (952691,481127), (972431,940117), (1620887,950962),
  (1622987,889796), (1623029,508463), (1733549,771596), (1783781,246248), (1821167,614579), (1867973,1658954),
  (1905383,1327961), (1945331,227479), (2068421,1249190), (2120621,1765006), (2190107,14189), (2228711,1730529),
  (2332661,66873), (2378891,292409), (3807053,2756134), (3810767,1168815), (4338011,1561375), (4657061,4410519),
  (4756421,455382), (4757783,1139209), (5125781,865576), (5233559,3860243), (5472023,4678901), (6934757,3933216),
  (7614107,2893371), (7614197,1185060), (7621541,5851090), (7964717,7899443), (8383589,8025762), (8948519,4815416),
  (9101861,5738152), (9105911,4436859), (9344471,4296365), (9517631,8061771)]
private def B1 : ℕ := 0x3787ab4aa3d7dd2f13d7b7c08c5eeaf1263ebe184320a178e7241d687e425ec3ad70f5a8f0500ff7e88d98ec231075a23ceec120ad20606aca6c5050a1db541eab89d41cf66997b34435405c5b8db846b0ed1d370bdf0b99294ecede90326cd5fc9540ff239560f8cc5e8dcdac14963b16f5afeeb62aaa41efc99fa86d6d6c8ce3e15a85e74648fa29922b5d21f23f5a6c5f748ea85e091c3ffb4b949e1cc2ca098fd65ed6239093b853ab25e716139cf60df1079
private theorem goodB1 : regular B1 := by
  have value : product B0 blockB1 = B1 := by decide +kernel
  exact value ▸ verified sieve_sound blockB1 B0 goodB0 (by decide +kernel)

private def blockB2 : List (ℕ × ℕ) := [
  (9532331,823201), (9538091,1098314), (9543623,9214405), (9810791,7083060)]
def B : ℕ := 0x5f771ef3f800744f6b177164912487ce9d0531d1df2cf6c2919b9dee0a0e96f8d3742deba62e458f09f2794f52e68639604cfd19a910e652aaff29ec79c4d65e35f959c7607685937ab560dd54ea47f6fde92f379a61e29dd1a1fa04d5e0ac3bf7ca0b1a4036c4f07b0174d9b63aaa0c9890b6b548e1323b579adfe65b543b3cec04c6ab8d1ff9c9e250305db8d07819def0842cd2f88e773dbe3c2c64a297514b57a088356d7d5273179d5f2304573b18cb6a44b33be388eac3b87c27e85f81
theorem goodB : regular B := by
  have value : product B1 blockB2 = B := by decide +kernel
  exact value ▸ verified sieve_sound blockB2 B1 goodB1 (by decide +kernel)

theorem A_large : 2^26254 < A := by decide +kernel
theorem B_large : 2^1534 < B := by decide +kernel

theorem A_admissible : admissible A := as_admissible goodA (by decide +kernel)

theorem coprime_of_inverse {a b w : ℕ} (inv : ((a % b)*w) % b = 1) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro q prime qa qb
  have qr := (Nat.dvd_mod_iff qb).mpr qa
  have qw : q ∣ ((a % b)*w) % b := (Nat.dvd_mod_iff qb).mpr (dvd_mul_of_dvd_left qr w)
  rw [inv] at qw
  exact prime.not_dvd_one qw

theorem coprime_products : A.Coprime B :=
  coprime_of_inverse (w := 0xda2d1b64dedc2fae9fbc9a2e67bf0d35f2725b0af90760e41b87f1e68d767df8b2f0835507d4410419d830a994c6d72f165795bfe4de97b3e3092150da4ee4e683bed276f6b548c94a02597791e9322d33f92ec9aca9faab1110c748596bce237a21bddef9f143e1c74ca555fa4dbbf8098fe0b51cbb432e6b0b392065f0cf809a0198a02c5d6fd9dcb4c150fe3727366f89505c6c1a05490751523220a3ad5dc9ff80910699defae0735f4ad7d0a3d4f81fda7c17e380abcb2b2b157e1326d) (by decide +kernel)

/-- Every positive n through this binary bound has a Toda prime different from five. -/
theorem bounded {n : ℕ} (pos : 0 < n) (bound : n ≤ 2^26254) :
    ∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p :=
  witness_from_nondivisor A_admissible
    (fun div => (not_lt_of_ge ((Nat.le_of_dvd pos div).trans bound)) A_large)

theorem covered_multiple {n : ℕ} (none : ¬∃ p : ℕ, p ≠ 5 ∧ IsTodaPrime n p) :
    A ∣ n := by
  by_contra missing
  exact none (witness_from_nondivisor A_admissible missing)

/-- A pair of disjoint admissible prime lists gives distinct Toda primes whenever
neither product divides n. -/
theorem two_outside_multiples {n : ℕ} (missingA : ¬A ∣ n) (missingB : ¬B ∣ n) :
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q :=
  two_of_coprime goodA goodB coprime_products missingA missingB

/-- McKean's Conjecture 1.3 holds throughout this initial interval. -/
theorem two_bounded {n : ℕ} (pos : 0 < n) (bound : n ≤ 2^1534) :
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  have within : n ≤ 2^26254 := bound.trans (by decide +kernel)
  exact two_outside_multiples
    (fun div => (not_lt_of_ge ((Nat.le_of_dvd pos div).trans within)) A_large)
    (fun div => (not_lt_of_ge ((Nat.le_of_dvd pos div).trans bound)) B_large)
end TodaClosure.Quantitative

namespace TodaClosure.Quantitative
open OMA.S_arxiv_2511_19744
open scoped Classical

/-- Indices in [1,X] where McKean's two-prime assertion fails. Index e represents e+1. -/
noncomputable def exceptions (X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun e => ¬∃ p q : ℕ,
    p ≠ q ∧ IsTodaPrime (e+1) p ∧ IsTodaPrime (e+1) q)

theorem exception_count (X : ℕ) : (exceptions X).card ≤ X/A + X/B := by
  let f (d : ℕ) := (Finset.range X).filter (fun e => d ∣ e+1)
  have subset : exceptions X ⊆ f A ∪ f B := by
    intro e here
    obtain ⟨inRange,none⟩ := Finset.mem_filter.mp here
    by_cases a : A ∣ e+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inRange,a⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨inRange,?_⟩
      by_contra b
      exact none (two_outside_multiples a b)
  exact (Finset.card_le_card subset).trans
    ((Finset.card_union_le (f A) (f B)).trans_eq
      (congrArg₂ (·+·) (Nat.card_multiples X A) (Nat.card_multiples X B)))

theorem exception_proportion (X : ℕ) : 2^1533 * (exceptions X).card ≤ X := by
  let k : ℕ := 2^1533
  have a : 2*k ≤ A := (show 2*k ≤ 2^26254 by decide +kernel).trans A_large.le
  have b : 2*k ≤ B := (show 2*k ≤ 2^1534 by decide +kernel).trans B_large.le
  have xa : (2*k)*(X/A) ≤ X :=
    (Nat.mul_le_mul_right (X/A) a).trans (Nat.mul_div_le X A)
  have xb : (2*k)*(X/B) ≤ X :=
    (Nat.mul_le_mul_right (X/B) b).trans (Nat.mul_div_le X B)
  have combined : 2*(k*(X/A + X/B)) ≤ X + X := by
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.add_le_add xa xb
  have avg : k*(X/A + X/B) ≤ X := by omega
  exact (Nat.mul_le_mul_left k (exception_count X)).trans avg

end TodaClosure.Quantitative

#print axioms TodaClosure.least_new_factor
#print axioms TodaClosure.witness_from_nondivisor
#print axioms TodaClosure.target_iff_unbounded
#print axioms TodaClosure.failure_iff_greatest
#print axioms TodaClosure.greatest_unique
#print axioms TodaClosure.common_multiple
#print axioms TodaClosure.predecessor_prefix
#print axioms TodaClosure.generated_iff
#print axioms TodaClosure.unbounded_primes_iff
#print axioms TodaClosure.all_positive_iff
#print axioms TodaClosure.ford_inclusion
#print axioms TodaClosure.ford_unbounded_suffices
#print axioms TodaClosure.Modular.prime_of_inverse
#print axioms TodaClosure.Modular.verified
#print axioms TodaClosure.Modular.two_of_coprime
#print axioms TodaClosure.Quantitative.bounded
#print axioms TodaClosure.Quantitative.covered_multiple
#print axioms TodaClosure.Quantitative.two_bounded
#print axioms TodaClosure.Quantitative.two_outside_multiples
#print axioms TodaClosure.Quantitative.exception_count
#print axioms TodaClosure.Quantitative.exception_proportion
