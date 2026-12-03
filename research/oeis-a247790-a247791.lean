import Mathlib

/-!
# The fourth terms of OEIS A247790 and A247791

For a positive integer n, let σ(n) be the sum of its positive divisors. A247791
lists in increasing order the primes p for which σ(σ(2q−1))=p for some prime q.
The theorem `PrimeSigmaFourth.fourth_term` identifies its fourth term as 2^61−1.
The input-prime enumeration has fourth term 500461553802019261, proved by
`PrimeSigmaInputFourth.fourth_input_term`. Both enumerations use zero-based index 3.

For nonsquare 2q−1 the proof classifies the odd integers with power-of-two divisor
sum as products of distinct Mersenne primes. It certifies exactly five pairs
through output 2^144−1. For square 2q−1 the kernel checks bounded repunit equations
and excludes every prime output through 2^61−1. All arithmetic certificates use
the Lean kernel. The input-ordered result also bounds the product of any two
exact prime-power divisor-sum factors and uses a dyadic bound for the outer value.

Jaroslav Krizek proposed the fourth output in 2014. Hiroaki Yamanouchi identified
the input, and Giovanni Resta's published input search covers the fourth term.
Sources are https://oeis.org/A247791, https://oeis.org/A247790 and https://oeis.org/A247821.

The modular-order certificate is adapted from KoaOkano's accepted
`proofs/OeisA231577.conjecture.R1.H1.R1.H2.R1.H1.lean`, whose repeated-squaring
code credits ehsanmok. The divisor-sum factorization and parity proofs are adapted from
Value-DD's merged `reductions/oeis-a247790.R1.lean` in lefttosolve2/open-math-agents.
This file is distributed under the repository's Apache-2.0 license.
-/

namespace PartialOrderPrime

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega


def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (pmf (Nat.size F + 1) b F N == 1) &&
  L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (pmf (Nat.size F+1) b F N == 1) &&
    L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,pmf_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end PartialOrderPrime
namespace PrimeSigmaWitness
set_option maxRecDepth 16000
theorem prime2 : Nat.Prime 2 := by norm_num1
theorem prime7 : Nat.Prime 7 := by norm_num1
theorem prime3 : Nat.Prime 3 := by norm_num1
theorem prime2389 : Nat.Prime 2389 := by norm_num1
theorem prime28669 : Nat.Prime 28669 := by
  apply PartialOrderPrime.sound (b:=4096) (L:=[(2389, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime2389
theorem prime257 : Nat.Prime 257 := by norm_num1
theorem prime17 : Nat.Prime 17 := by norm_num1
theorem prime131071 : Nat.Prime 131071 := by
  apply PartialOrderPrime.sound (b:=100718) (L:=[(257, 1), (17, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime257
  · exact prime17
theorem prime13 : Nat.Prime 13 := by norm_num1
theorem prime8191 : Nat.Prime 8191 := by
  apply PartialOrderPrime.sound (b:=5964) (L:=[(13, 1), (7, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime13
  · exact prime7
theorem prime23 : Nat.Prime 23 := by norm_num1
theorem prime126961 : Nat.Prime 126961 := by
  apply PartialOrderPrime.sound (b:=56573) (L:=[(23, 2)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime23
theorem prime73 : Nat.Prime 73 := by norm_num1
theorem prime19 : Nat.Prime 19 := by norm_num1
theorem prime524287 : Nat.Prime 524287 := by
  apply PartialOrderPrime.sound (b:=10394) (L:=[(73, 1), (19, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime73
  · exact prime19
theorem prime31 : Nat.Prime 31 := by norm_num1
theorem prime421 : Nat.Prime 421 := by norm_num1
theorem prime117881 : Nat.Prime 117881 := by
  apply PartialOrderPrime.sound (b:=52583) (L:=[(421, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime421
theorem prime6126039809 : Nat.Prime 6126039809 := by
  apply PartialOrderPrime.sound (b:=4341363785) (L:=[(117881, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime117881
theorem prime500461553802019261 : Nat.Prime 500461553802019261 := by
  apply PartialOrderPrime.sound (b:=207938043110294959) (L:=[(6126039809, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime6126039809
theorem prime1321 : Nat.Prime 1321 := by norm_num1
theorem prime331 : Nat.Prime 331 := by norm_num1
theorem prime151 : Nat.Prime 151 := by norm_num1
theorem prime61 : Nat.Prime 61 := by norm_num1
theorem prime2305843009213693951 : Nat.Prime 2305843009213693951 := by
  apply PartialOrderPrime.sound (b:=2254674356018424053) (L:=[(1321, 1), (331, 1), (151, 1), (61, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact prime1321
  · exact prime331
  · exact prime151
  · exact prime61
theorem prime127 : Nat.Prime 127 := by norm_num1
theorem prime2147483647 : Nat.Prime 2147483647 := by
  apply PartialOrderPrime.sound (b:=1415456845) (L:=[(331, 1), (151, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime331
  · exact prime151
theorem prime131 : Nat.Prime 131 := by norm_num1
theorem prime6551 : Nat.Prime 6551 := by
  apply PartialOrderPrime.sound (b:=4794) (L:=[(131, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime131
theorem prime8896259 : Nat.Prime 8896259 := by
  apply PartialOrderPrime.sound (b:=6311978) (L:=[(6551, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime6551
theorem prime29 : Nat.Prime 29 := by norm_num1
theorem prime56377 : Nat.Prime 56377 := by
  apply PartialOrderPrime.sound (b:=256) (L:=[(29, 1), (3, 5)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime29
  · exact prime3
theorem prime3946391 : Nat.Prime 3946391 := by
  apply PartialOrderPrime.sound (b:=1733924) (L:=[(56377, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime56377
theorem prime772378561927919 : Nat.Prime 772378561927919 := by
  apply PartialOrderPrime.sound (b:=4194304) (L:=[(8896259, 1), (3946391, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime8896259
  · exact prime3946391
theorem prime11 : Nat.Prime 11 := by norm_num1
theorem prime5 : Nat.Prime 5 := by norm_num1
theorem prime5501 : Nat.Prime 5501 := by
  apply PartialOrderPrime.sound (b:=16) (L:=[(11, 1), (5, 3)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime11
  · exact prime5
theorem prime6007093 : Nat.Prime 6007093 := by
  apply PartialOrderPrime.sound (b:=2617005) (L:=[(5501, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime5501
theorem prime372896305069 : Nat.Prime 372896305069 := by
  apply PartialOrderPrime.sound (b:=13519929735) (L:=[(6007093, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime6007093
theorem prime41200959247007507599991684218677489649 : Nat.Prime 41200959247007507599991684218677489649 := by
  apply PartialOrderPrime.sound (b:=2843850882720173064419765407199509826) (L:=[(772378561927919, 1), (372896305069, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime772378561927919
  · exact prime372896305069
theorem prime174763 : Nat.Prime 174763 := by
  apply PartialOrderPrime.sound (b:=99272) (L:=[(73, 1), (19, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime73
  · exact prime19
theorem prime699053 : Nat.Prime 699053 := by
  apply PartialOrderPrime.sound (b:=16) (L:=[(174763, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime174763
theorem prime77158673929 : Nat.Prime 77158673929 := by
  apply PartialOrderPrime.sound (b:=19746619458) (L:=[(699053, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime699053
theorem prime1289 : Nat.Prime 1289 := by norm_num1
theorem prime649657 : Nat.Prime 649657 := by
  apply PartialOrderPrime.sound (b:=592742) (L:=[(1289, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime1289
theorem prime92737 : Nat.Prime 92737 := by
  apply PartialOrderPrime.sound (b:=33082) (L:=[(23, 1), (7, 1), (3, 2)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime23
  · exact prime7
  · exact prime3
theorem prime170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 := by
  apply PartialOrderPrime.sound (b:=56325798317615048355153982145819889695) (L:=[(77158673929, 1), (649657, 1), (92737, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime77158673929
  · exact prime649657
  · exact prime92737
theorem prime1451 : Nat.Prime 1451 := by norm_num1
theorem prime8707 : Nat.Prime 8707 := by
  apply PartialOrderPrime.sound (b:=64) (L:=[(1451, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl
  · exact prime1451
theorem prime1913 : Nat.Prime 1913 := by norm_num1
theorem prime2931542417 : Nat.Prime 2931542417 := by
  apply PartialOrderPrime.sound (b:=1906092887) (L:=[(8707, 1), (1913, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact prime8707
  · exact prime1913
theorem prime2113 : Nat.Prime 2113 := by norm_num1
theorem prime683 : Nat.Prime 683 := by norm_num1
theorem prime618970019642690137449562111 : Nat.Prime 618970019642690137449562111 := by
  apply PartialOrderPrime.sound (b:=178461710252790730965395554) (L:=[(2931542417, 1), (2113, 1), (683, 1)]) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact prime2931542417
  · exact prime2113
  · exact prime683
theorem sigmaPrime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp)

theorem geom (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigmaTwoPow (e : ℕ) : ArithmeticFunction.sigma 1 (2^e) = 2^(e+1)-1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom (e+1)
  omega

end PrimeSigmaWitness

namespace PrimeSigmaWitness

lemma mulValue {u v U V : ℕ} (h : Nat.Coprime u v)
    (hu : ArithmeticFunction.sigma 1 u=U) (hv : ArithmeticFunction.sigma 1 v=V) :
    ArithmeticFunction.sigma 1 (u*v) = U*V :=
  (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h).trans (congrArg₂ (· * ·) hu hv)

lemma pairValue {q n y k p : ℕ} (hn : 2*q-1=n) (hy : ArithmeticFunction.sigma 1 n=y)
    (hk : y=2^k) (hp : 2^(k+1)-1=p) :
    (∑ d ∈ (∑ z ∈ (2*q-1).divisors, z).divisors, d) = p := by
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact (congrArg (ArithmeticFunction.sigma 1) (((congrArg (ArithmeticFunction.sigma 1) hn).trans hy).trans hk)).trans
    ((sigmaTwoPow k).trans hp)
theorem witness3 : Nat.Prime 2 ∧ Nat.Prime 7 ∧
    (∑ d ∈ (∑ z ∈ (2*2-1:ℕ).divisors, z).divisors, d) = 7 :=
  ⟨prime2, prime7, pairValue (n:=3) (y:=(3+1)) (k:=2)
    (by decide +kernel) (sigmaPrime prime3) (by decide +kernel) (by decide +kernel)⟩
theorem witness17 : Nat.Prime 28669 ∧ Nat.Prime 131071 ∧
    (∑ d ∈ (∑ z ∈ (2*28669-1:ℕ).divisors, z).divisors, d) = 131071 :=
  ⟨prime28669, prime131071, pairValue (n:=7 * 8191) (y:=(7+1) * (8191+1)) (k:=16)
    (by decide +kernel) (mulValue (by decide +kernel) (sigmaPrime prime7) (sigmaPrime prime8191)) (by decide +kernel) (by decide +kernel)⟩
theorem witness19 : Nat.Prime 126961 ∧ Nat.Prime 524287 ∧
    (∑ d ∈ (∑ z ∈ (2*126961-1:ℕ).divisors, z).divisors, d) = 524287 :=
  ⟨prime126961, prime524287, pairValue (n:=31 * 8191) (y:=(31+1) * (8191+1)) (k:=18)
    (by decide +kernel) (mulValue (by decide +kernel) (sigmaPrime prime31) (sigmaPrime prime8191)) (by decide +kernel) (by decide +kernel)⟩
theorem witness61 : Nat.Prime 500461553802019261 ∧ Nat.Prime 2305843009213693951 ∧
    (∑ d ∈ (∑ z ∈ (2*500461553802019261-1:ℕ).divisors, z).divisors, d) = 2305843009213693951 :=
  ⟨prime500461553802019261, prime2305843009213693951, pairValue (n:=7 * 127 * 524287 * 2147483647) (y:=(7+1) * (127+1) * (524287+1) * (2147483647+1)) (k:=60)
    (by decide +kernel) (mulValue (by decide +kernel) (mulValue (by decide +kernel) (mulValue (by decide +kernel) (sigmaPrime prime7) (sigmaPrime prime127)) (sigmaPrime prime524287)) (sigmaPrime prime2147483647)) (by decide +kernel) (by decide +kernel)⟩
theorem witness127 : Nat.Prime 41200959247007507599991684218677489649 ∧ Nat.Prime 170141183460469231731687303715884105727 ∧
    (∑ d ∈ (∑ z ∈ (2*41200959247007507599991684218677489649-1:ℕ).divisors, z).divisors, d) = 170141183460469231731687303715884105727 :=
  ⟨prime41200959247007507599991684218677489649, prime170141183460469231731687303715884105727, pairValue (n:=31 * 8191 * 524287 * 618970019642690137449562111) (y:=(31+1) * (8191+1) * (524287+1) * (618970019642690137449562111+1)) (k:=126)
    (by decide +kernel) (mulValue (by decide +kernel) (mulValue (by decide +kernel) (mulValue (by decide +kernel) (sigmaPrime prime31) (sigmaPrime prime8191)) (sigmaPrime prime524287)) (sigmaPrime prime618970019642690137449562111)) (by decide +kernel) (by decide +kernel)⟩
end PrimeSigmaWitness


namespace PrimeSigmaMersenne
open Finset

def rep (b n : ℕ) := ∑ i ∈ range n, b^i

lemma rep_succ (b n : ℕ) : rep b (n+1)=rep b n+b^n := sum_range_succ _ _
lemma rep_add (b n k : ℕ) : rep b (n+k)=rep b n+b^n*rep b k := by
  simp [rep, Finset.sum_range_add, pow_add, Finset.mul_sum]
lemma rep_mul (b m k : ℕ) : rep b (m*k)=rep b m*rep (b^m) k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [Nat.mul_succ, rep_add, ih, rep_succ, pow_mul]
    ring

lemma rep_ge {b : ℕ} (hb : 0 < b) (n : ℕ) : n ≤ rep b n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [rep_succ]
    have h := pow_pos hb n
    omega

lemma rep_gt {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) : n < rep b n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [rep_succ]
  have h := Nat.le_self_pow (by omega : k ≠ 0) b
  have h' := rep_ge (by omega : 0 < b) k
  omega

def mers (h : ℕ) := 2^h-1

lemma geom_parity (b k : ℕ) (ho : Odd b) : rep b k % 2 = k % 2 := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep_succ, Nat.add_mod, ih]
    have h := Nat.odd_iff.mp (ho.pow : Odd (b^k))
    omega

lemma large_power_two_even {x e : ℕ} (hx : 1 < x) (hd : x ∣ 2^e) : Even x := by
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | zero => simp at hx
  | succ k => exact (Even.mul_left (by decide : Even (2:ℕ)) (2^k))

theorem prime_block {b v e : ℕ} (hb : b.Prime) (ho : Odd b) (hv : 0 < v)
    (hd : ArithmeticFunction.sigma 1 (b^v) ∣ 2^e) :
    v = 1 ∧ ∃ h, 2 ≤ h ∧ b+1 = 2^h := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hb] at hd
  change rep b (v+1) ∣ 2^e at hd
  have hr := rep_gt hb.one_lt (show 2 ≤ v+1 by omega)
  have hev := large_power_two_even (show 1 < rep b (v+1) by omega) hd
  have hpar := geom_parity b (v+1) ho
  have hpa := Nat.even_iff.mp hev
  have htwo : 2 ∣ v+1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨d,hd2⟩ := htwo
  have hd1 : 0<d := by omega
  have d_one : d=1 := by
    by_contra h
    have h2 : 2 ≤ d := by omega
    rcases Nat.even_or_odd d with hde | hdo
    · obtain ⟨t,ht⟩ := hde
      have eq : v+1=4*t := by omega
      rw [eq,rep_mul] at hd
      have hdf : rep b 4 ∣ 2^e := (dvd_mul_right _ _).trans hd
      have hf : rep b 4=(b+1)*(b^2+1) := by
        simp [rep, Finset.sum_range_succ]; ring
      rw [hf] at hdf
      obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_left _ _).trans hdf)
      obtain ⟨z,hz⟩ := ho
      have hmod : (b^2+1)%4=2 := by
        rw [hz]
        have eq' : (2*z+1)^2+1=4*(z^2+z)+2 := by ring
        rw [eq']; omega
      have hl : 2 < b^2+1 := by nlinarith [hb.two_le, Nat.mul_le_mul hb.two_le hb.two_le]
      have hk2 : 2 ≤ k := by by_contra! h'; interval_cases k <;> omega
      have h4 : 2^2 ∣ 2^k := pow_dvd_pow 2 hk2
      rw [←hk] at h4
      have hbad := Nat.mod_eq_zero_of_dvd h4
      omega
    · rw [hd2, Nat.mul_comm 2 d, rep_mul] at hd
      have hdf : rep b d ∣ 2^e := (dvd_mul_right _ _).trans hd
      have hr' := rep_gt hb.one_lt h2
      have he' := Nat.even_iff.mp (large_power_two_even (by omega : 1<rep b d) hdf)
      have ho' := Nat.odd_iff.mp hdo
      have hh := geom_parity b d ho
      omega
  have hv1 : v=1 := by omega
  subst v
  have hre : rep b (1+1)=b+1 := by simp [rep,Finset.sum_range_succ,Nat.add_comm]
  rw [hre] at hd
  obtain ⟨h,_,hh⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  refine ⟨rfl,h,?_,hh⟩
  have hb2 := hb.two_le
  by_contra! h'
  interval_cases h <;> omega

/-- Odd integers with power-of-two divisor sum are exactly products of distinct Mersenne primes
in the forward direction needed for finite enumeration. Each chosen exponent contributes additively. -/
theorem shape (x : ℕ) : Odd x → ∀ e, ArithmeticFunction.sigma 1 x ∣ 2^e →
    ∃ T : Finset ℕ, (∀ h ∈ T, 2 ≤ h ∧ (mers h).Prime) ∧
      (∏ h ∈ T, mers h)=x ∧ ArithmeticFunction.sigma 1 x=2^(∑ h ∈ T, h) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro h; exact False.elim ((by decide : ¬Odd (0:ℕ)) h)
  | prime_pow b v hb =>
    intro ho e hd
    by_cases h0 : v=0
    · subst v
      exact ⟨∅,by simp,by simp,by simp⟩
    have hv := Nat.pos_of_ne_zero h0
    have hbo := ho.of_dvd_nat (dvd_pow_self b h0)
    obtain ⟨rfl,h,hh,he⟩ := prime_block hb hbo hv hd
    have hm : mers h=b := by unfold mers; omega
    refine ⟨{h},?_,by simp [hm],?_⟩
    · simpa [hm] using And.intro hh hb
    · rw [ArithmeticFunction.sigma_one_apply_prime_pow hb]
      simp [sum_range_succ, Nat.add_comm] at he ⊢
      omega
  | coprime u v hu hv hcop ihu ihv =>
    intro ho e hd
    obtain ⟨hou,hov⟩ := Nat.odd_mul.mp ho
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hd
    obtain ⟨U,Upr,Uprod,Uexp⟩ := ihu hou e ((dvd_mul_right _ _).trans hd)
    obtain ⟨V,Vpr,Vprod,Vexp⟩ := ihv hov e ((dvd_mul_left _ _).trans hd)
    have hdisj : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro h hu hv
      have hdu : mers h ∣ u := Uprod ▸ Finset.dvd_prod_of_mem mers hu
      have hdv : mers h ∣ v := Vprod ▸ Finset.dvd_prod_of_mem mers hv
      exact (Upr h hu).2.not_dvd_one (hcop ▸ Nat.dvd_gcd hdu hdv)
    refine ⟨U ∪ V, ?_,?_,?_⟩
    · intro h hh
      exact (Finset.mem_union.mp hh).elim (Upr h) (Vpr h)
    · rw [Finset.prod_union hdisj,Uprod,Vprod]
    · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,Uexp,Vexp,
          Finset.sum_union hdisj,pow_add]

end PrimeSigmaMersenne


namespace PrimeSigmaMersenne
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def exponents : Finset ℕ := {2,3,5,7,13,17,19,31,61,89,107,127}
def witnesses : Finset (ℕ × ℕ) := {(2,7),(28669,131071),(126961,524287),(500461553802019261,2305843009213693951),(41200959247007507599991684218677489649,170141183460469231731687303715884105727)}
def badDivisor (h : ℕ) : ℕ := ([0,0,0,0,3,0,3,0,3,7,3,0,3,0,3,7,3,0,3,0,3,7,3,0,3,31,3,7,3,0,3,0,3,7,3,31,3,0,3,7,3,0,3,0,3,7,3,0,3,127,3,7,3,0,3,31,3,7,3,0,3,0,3,7,3,31,3,0,3,7,3,0,3,0,3,7,3,127,3,0,3,7,3,0,3,31,3,7,3,0,3,127,3,7,3,31,3,0,3,7,3,0,3,0,3,7,3,0,3,0,3,7,3,0,3,31,3,7,3,127,3,2047,3,7,3,31,3,0,3,7,3,0,3,127,3,7,3,0,3,0,3,7,3,2047,3] : List ℕ)[h]?.getD 0
def fermatBase (h : ℕ) : ℕ := ([1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,3,1,3,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,3,1,1,1,1,1,1,1,3,1,1,1,3,1,3,1,1,1,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,3,1,3,1,1,1,1,1,3,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,3,1,1,1,1,1] : List ℕ)[h]?.getD 1

/-- Every omitted exponent through 144 is witnessed by a proper divisor, a failed Fermat test, or a value below two. -/
theorem exponentTable : ∀ h ∈ List.range 145, h ∈ exponents ∨ mers h ≤ 1 ∨
    (1 < badDivisor h ∧ badDivisor h < mers h ∧ badDivisor h ∣ mers h) ∨
    ((fermatBase h).Coprime (mers h) ∧
      PartialOrderPrime.pmf 145 (fermatBase h) (mers h-1) (mers h) ≠ 1) := by decide +kernel

lemma primeExponent {h : ℕ} (hh : h ≤ 144) (hp : (mers h).Prime) : h ∈ exponents := by
  rcases exponentTable h (List.mem_range.mpr (by omega)) with ok | low | ⟨h1,h2,hd⟩ | ⟨hc,hf⟩
  · exact ok
  · have := hp.two_le; omega
  · rcases (Nat.dvd_prime hp).mp hd with hx|hx <;> omega
  · exfalso
    apply hf
    rw [PartialOrderPrime.pmf_eq]
    have hh := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hh
    change (fermatBase h)^(mers h-1) % mers h = 1 % mers h at hh
    exact hh.trans (Nat.mod_eq_of_lt hp.one_lt)

def rows : List (Finset ℕ × ℕ) := [({2},0),({3,13},0),({5,7},11),({5,13},0),({13,17},19),({17,89},13),({19,107},5),({2,3,7},2),({2,3,13},2),({2,17,107},2),({3,5,19,61},5),({3,7,17,61},5),({3,7,19,31},0),({5,7,17,31},5),({5,13,19,89},0),({7,13,17,89},715876954579),({2,3,5,7,13},2),({2,3,5,7,89},2),({2,3,5,17,61},2),({2,3,5,19,31},2),({2,3,7,17,31},2),({2,3,13,19,89},2),({2,5,7,13,61},2),({2,5,7,31,61},2),({2,5,13,17,89},2),({2,7,17,19,61},2),({2,13,19,31,61},2),({3,5,7,13,17,61},5),({3,5,7,19,31,61},23),({3,5,13,17,19,31},67),({2,3,5,7,17,31,61},2)]
def sumExp (T : Finset ℕ) := (∑ h ∈ T, h)+1
def input (T : Finset ℕ) := ((∏ h ∈ T, mers h)+1)/2

theorem rowTable : ∀ z ∈ rows, (input z.1, mers (sumExp z.1)) ∈ witnesses ∨
    (1 < z.2 ∧ z.2 < input z.1 ∧ z.2 ∣ input z.1) := by decide +kernel

theorem subsetTable : ∀ T ∈ exponents.powerset, sumExp T ∈ exponents → T ∈ rows.map Prod.fst := by
  decide +kernel

lemma pairMem {T : Finset ℕ} (hsub : T ⊆ exponents) (hOut : sumExp T ∈ exponents)
    (hq : (input T).Prime) : (input T, mers (sumExp T)) ∈ witnesses := by
  obtain ⟨z,hz,hT⟩ := List.mem_map.mp (subsetTable T (Finset.mem_powerset.mpr hsub) hOut)
  subst T
  rcases rowTable z hz with h | ⟨h1,h2,hd⟩
  · exact h
  · rcases (Nat.dvd_prime hq).mp hd with he|he <;> omega
end PrimeSigmaMersenne


-- Divisor-sum parity and factorization lemmas from Value-DD, merged A247790.R1.
namespace PrimeSigmaFiniteResult
/-- If `σ(s)` is prime then `s` is a prime power `p ^ v` with `v ≥ 1`. -/
lemma sigma_prime_pow (s : ℕ) (h : (ArithmeticFunction.sigma 1 s).Prime) :
    ∃ p v : ℕ, p.Prime ∧ 0 < v ∧ s = p ^ v := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_zero h
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.sigma_one] at h
    exact Nat.not_prime_one h
  have hp : s.minFac.Prime := Nat.minFac_prime hs1
  obtain ⟨v, t, hpt, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs0 s.minFac hp.one_lt.ne'
  have hcop : Nat.Coprime (s.minFac ^ v) t :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  have h' := h
  rw [hst, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    Nat.prime_mul_iff] at h'
  rcases h' with ⟨_, ht⟩ | ⟨_, hv⟩
  · rw [ArithmeticFunction.sigma_eq_one_iff] at ht
    rw [ht, mul_one] at hst
    refine ⟨s.minFac, v, hp, ?_, hst⟩
    rcases Nat.eq_zero_or_pos v with hv | hv
    · exfalso
      rw [hv, pow_zero] at hst
      exact hs1 hst
    · exact hv
  · rw [ArithmeticFunction.sigma_eq_one_iff] at hv
    exfalso
    apply hpt
    rw [hv, one_mul] at hst
    rw [← hst]
    exact Nat.minFac_dvd s

/-- `1 + 2 + ... + 2 ^ (n - 1) + 1 = 2 ^ n`. -/
lemma geom2 (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- For odd `r`, `1 + r + ... + r ^ (n - 1) ≡ n (mod 2)`. -/
lemma sum_pow_mod_two (r : ℕ) (hr : Odd r) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.odd_iff.mp (Odd.pow hr : Odd (r ^ n))
    omega

/-- For an odd prime `t`, if `σ(t ^ v)` is odd then `v` is even. -/
lemma even_of_odd_sigma (t v : ℕ) (ht : t.Prime) (hto : Odd t)
    (h : Odd (ArithmeticFunction.sigma 1 (t ^ v))) : Even v := by
  have hpar := sum_pow_mod_two t hto (v + 1)
  rw [← ArithmeticFunction.sigma_one_apply_prime_pow ht] at hpar
  have h1 := Nat.odd_iff.mp h
  exact Nat.even_iff.mpr (by omega)

/-- An odd number whose `σ` is odd is a perfect square. -/
lemma odd_sigma_sq : ∀ m : ℕ, Odd m → Odd (ArithmeticFunction.sigma 1 m) → ∃ n, m = n ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hs
    by_cases hm1 : m = 1
    · exact ⟨1, by rw [hm1]; norm_num⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact absurd hm (by decide)
    have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hpo : Odd m.minFac := hm.of_dvd_nat (Nat.minFac_dvd m)
    obtain ⟨v, t, hpt, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 m.minFac hp.one_lt.ne'
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    generalize m.minFac = q at hp hpo hpt hst hdvd
    subst hst
    have hcop : Nat.Coprime (q ^ v) t :=
      Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.odd_mul] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hv : Even v := even_of_odd_sigma q v hp hpo hs1
    have hv0 : 0 < v := by
      rcases Nat.eq_zero_or_pos v with h | h
      · exfalso
        apply hpt
        rw [h, pow_zero, one_mul] at hdvd
        exact hdvd
      · exact h
    have hto : Odd t := (Nat.odd_mul.mp hm).2
    have ht0 : 0 < t := hto.pos
    have hqv : 1 < q ^ v := Nat.one_lt_pow hv0.ne' hp.one_lt
    have htlt : t < q ^ v * t := by nlinarith
    obtain ⟨n, rfl⟩ := ih t htlt hto hs2
    obtain ⟨j, rfl⟩ := hv
    exact ⟨q ^ j * n, by ring⟩


lemma inner_power_two {n : ℕ} (ho : Odd n) (hn : ¬IsSquare n)
    (hp : (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n)).Prime) :
    ∃ e : ℕ, ArithmeticFunction.sigma 1 n=2^e := by
  obtain ⟨r,e,hr,_,he⟩ := sigma_prime_pow _ hp
  rcases hr.eq_two_or_odd' with rfl|hro
  · exact ⟨e,he⟩
  · exfalso
    have h : Odd (ArithmeticFunction.sigma 1 n) := he ▸ hro.pow
    obtain ⟨x,hx⟩ := odd_sigma_sq n ho h
    exact hn ⟨x, by simpa [pow_two] using hx⟩

/-- All prime pairs with nonsquare input and output below 2^144 are among these five. -/
theorem nonsquare_upper {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hn : ¬IsSquare (2*q-1))
    (heq : (∑ d ∈ (∑ z ∈ (2*q-1).divisors,z).divisors,d)=p)
    (hlen : p < 2^144) : (q,p) ∈ PrimeSigmaMersenne.witnesses := by
  have hg : ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (2*q-1)) = p := by
    simpa only [ArithmeticFunction.sigma_one_apply] using heq
  have hq2 := hq.two_le
  have ho : Odd (2*q-1) := ⟨q-1, by omega⟩
  obtain ⟨e,he⟩ := inner_power_two ho hn (hg ▸ hp)
  obtain ⟨T,hT,hprod,hsum⟩ := PrimeSigmaMersenne.shape _ ho e (dvd_of_eq he)
  have hgeom := geom2 ((∑ i ∈ T, i)+1)
  rw [hsum,ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two] at hg
  have hms : PrimeSigmaMersenne.mers (PrimeSigmaMersenne.sumExp T)=p := by
    unfold PrimeSigmaMersenne.mers PrimeSigmaMersenne.sumExp
    omega
  have hpow : 2^(PrimeSigmaMersenne.sumExp T) ≤ 2^144 := by
    unfold PrimeSigmaMersenne.mers at hms
    omega
  have hsle : PrimeSigmaMersenne.sumExp T ≤ 144 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  have hsub : T ⊆ PrimeSigmaMersenne.exponents := by
    intro h hh
    have hh' : h ≤ ∑ i ∈ T, i := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hh
    apply PrimeSigmaMersenne.primeExponent _ (hT h hh).2
    unfold PrimeSigmaMersenne.sumExp at hsle
    omega
  have hout := PrimeSigmaMersenne.primeExponent hsle (hms ▸ hp)
  have hinput : PrimeSigmaMersenne.input T=q := by
    unfold PrimeSigmaMersenne.input
    rw [hprod]
    omega
  have result := PrimeSigmaMersenne.pairMem hsub hout (hinput ▸ hq)
  rwa [hinput,hms] at result

end PrimeSigmaFiniteResult

namespace PrimeSigmaFiniteResult
open PrimeSigmaMersenne

lemma ofWitness {q p z : ℕ} (hw : q.Prime ∧ p.Prime ∧ (∑ d ∈ (∑ y ∈ (2*q-1).divisors,y).divisors,d)=p)
    (hlo : z^2 < 2*q-1) (hhi : 2*q-1 < (z+1)^2) (hp : p<2^144) :
    q.Prime ∧ p.Prime ∧ ¬ IsSquare (2*q-1) ∧
    (∑ d ∈ (∑ y ∈ (2*q-1).divisors,y).divisors,d)=p ∧ p < 2^144 := by
  refine ⟨hw.1,hw.2.1,?_,hw.2.2,hp⟩
  rintro ⟨d,hd⟩
  rw [←pow_two] at hd
  rcases Nat.lt_or_ge z d with h|h
  · have hh := Nat.pow_le_pow_left (show z+1≤d by omega) 2; omega
  · have hh := Nat.pow_le_pow_left h 2; omega

theorem exact_nonsquare_pairs (q p : ℕ) :
    (q.Prime ∧ p.Prime ∧ ¬ IsSquare (2*q-1) ∧
      (∑ d ∈ (∑ y ∈ (2*q-1).divisors,y).divisors,d)=p ∧ p < 2^144)
    ↔ (q,p) ∈ witnesses := by
  constructor
  · rintro ⟨hq,hp,hn,heq,hlen⟩
    exact nonsquare_upper hq hp hn heq hlen
  · intro h
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at h

    rcases h with h | h | h | h | h

    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ofWitness (z:=1) PrimeSigmaWitness.witness3 (by decide +kernel) (by decide +kernel) (by decide)

    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ofWitness (z:=239) PrimeSigmaWitness.witness17 (by decide +kernel) (by decide +kernel) (by decide)

    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ofWitness (z:=503) PrimeSigmaWitness.witness19 (by decide +kernel) (by decide +kernel) (by decide)

    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ofWitness (z:=1000461447) PrimeSigmaWitness.witness61 (by decide +kernel) (by decide +kernel) (by decide)

    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ofWitness (z:=9077550247396872173) PrimeSigmaWitness.witness127 (by decide +kernel) (by decide +kernel) (by decide)

end PrimeSigmaFiniteResult


namespace PrimeSigmaRepunit
open Finset
export PrimeSigmaMersenne (rep rep_succ rep_add rep_mul rep_ge rep_gt)

lemma geom_id {b : ℕ} (hb : 1 < b) (n : ℕ) : (b-1)*rep b n+1=b^n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep_succ, mul_add, ← Nat.add_right_comm, ih, pow_succ]
    have hh : b-1+1=b := by omega
    nlinarith only [congrArg (fun t : ℕ => t*b^n) hh]

lemma prime_dvd_base_power_sub {b n a j : ℕ} (hb : 1 < b) (hj : 0 < j)
    (hg : rep b n=a^j) : a ∣ b^n-1 := by
  have he := geom_id hb n
  have : b^n-1=(b-1)*rep b n := by omega
  rw [this,hg]
  exact dvd_mul_of_dvd_right (dvd_pow_self a hj.ne') _

/-- A repunit that is a pure odd prime power cannot have base 1 modulo that prime. -/
theorem no_base_one {b n a j : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (ha : a.Prime) (hao : Odd a)
    (hg : rep b n=a^j) : ¬ a ∣ b-1 := by
  intro hd
  have hnd : ¬ a ∣ b := by
    intro hab
    have h := Nat.dvd_sub hab hd
    have h1 : b-(b-1)=1 := by omega
    exact ha.not_dvd_one (h1 ▸ h)
  have ht := Nat.emultiplicity_pow_sub_pow ha hao (y:=1) hd hnd n
  have h := geom_id hb n
  have hi : b^n-1=(b-1)*rep b n := by omega
  rw [one_pow,hi,emultiplicity_mul ha.prime,hg,emultiplicity_pow_self ha.ne_zero ha.prime.not_isUnit] at ht
  have hf : FiniteMultiplicity a (b-1) := Nat.finiteMultiplicity_iff.mpr ⟨ha.ne_one, by omega⟩
  have hj : (j : ℕ∞) = emultiplicity a n :=
    WithTop.add_left_cancel (finiteMultiplicity_iff_emultiplicity_ne_top.mp hf) ht
  have hd' : a^j ∣ n := pow_dvd_iff_le_emultiplicity.mpr hj.le
  have hle := Nat.le_of_dvd (by omega : 0 < n) hd'
  have hg' := rep_gt hb hn
  omega

/-- The digit count of a proper repunit whose sole prime factor is odd must be prime. -/
theorem length_prime {b n a j : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (ha : a.Prime) (hao : Odd a)
    (hg : rep b n=a^j) : n.Prime := by
  by_contra hc
  obtain ⟨u,hu,hu1,hun⟩ := Nat.exists_dvd_of_not_prime hn hc
  obtain ⟨v, hv⟩ := hu
  have hu2 : 2 ≤ u := by by_contra! h; interval_cases u <;> simp_all
  have hv2 : 2 ≤ v := by by_contra! h; interval_cases v <;> simp_all
  rw [hv,rep_mul] at hg
  have hdu : rep b u ∣ a^j := hg ▸ dvd_mul_right _ _
  have hdv : rep (b^u) v ∣ a^j := hg ▸ dvd_mul_left _ _
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow ha).mp hdu
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow ha).mp hdv
  have hi0 : 0 < i := by
    have hh := rep_gt hb hu2
    by_contra! h; rw [show i=0 by omega, pow_zero] at hi; omega
  exact no_base_one (Nat.one_lt_pow (by omega : u≠0) hb) hv2 ha hao hk (prime_dvd_base_power_sub hb hi0 hi)

/-- Every such length divides one less than the unique prime factor. -/
theorem length_dvd {b n a j : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (ha : a.Prime) (hao : Odd a)
    (hg : rep b n=a^j) : n ∣ a-1 := by
  have hj : 0 < j := by
    have h := rep_gt hb hn
    by_contra! h'; rw [show j=0 by omega,pow_zero] at hg; omega
  have hnp := length_prime hb hn ha hao hg
  have hnd := no_base_one hb hn ha hao hg
  have hbd := prime_dvd_base_power_sub hb hj hg
  let : Fact a.Prime := ⟨ha⟩
  let z : ZMod a := b
  have hob : 0 < b^n := pow_pos (by omega) n
  have ho : z^n=1 := by
    change (b : ZMod a)^n=1
    rw [←Nat.cast_pow, ←Nat.cast_one (R:=ZMod a)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.modEq_iff_dvd' hob).mpr hbd).symm
  have hne : z ≠ 1 := by
    intro hz
    apply hnd
    apply (Nat.modEq_iff_dvd' (show 1 ≤ b by omega)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [z] using hz.symm
  have hnz : z ≠ 0 := by
    intro h; rw [h,zero_pow (by omega : n≠0)] at ho; exact zero_ne_one ho
  have hord : orderOf z = n :=
    ((Nat.dvd_prime hnp).mp (orderOf_dvd_of_pow_eq_one ho)).resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))
  rw [←hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)

end PrimeSigmaRepunit


-- Prime-power and parity lemmas follow Value-DD, merged A247790.R1.
namespace PrimeSigmaSmallPowers
export PrimeSigmaFiniteResult (sigma_prime_pow sum_pow_mod_two)

/-- For an odd prime `r`, if `σ(r ^ e)` is prime then `e` is even. -/
lemma even_exp (r e : ℕ) (hr : r.Prime) (hro : Odd r)
    (h : (ArithmeticFunction.sigma 1 (r ^ e)).Prime) : Even e := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨j, rfl⟩ := hodd
  have hpar := sum_pow_mod_two r hro (2 * j + 1 + 1)
  rw [← ArithmeticFunction.sigma_one_apply_prime_pow hr] at hpar
  have h2 : 2 ∣ ArithmeticFunction.sigma 1 (r ^ (2 * j + 1)) := by omega
  have hbig : 3 ≤ ArithmeticFunction.sigma 1 (r ^ (2 * j + 1)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hr]
    have h3 : 3 ≤ r := by
      rcases hr.eq_two_or_odd' with h | h
      · subst h
        exact absurd hro (by decide)
      · have := hr.two_le
        rcases h with ⟨i, hi⟩
        omega
    have hle : r ^ (2 * j + 1) ≤ ∑ k ∈ Finset.range (2 * j + 1 + 1), r ^ k :=
      Finset.single_le_sum (f := fun k => r ^ k) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ _)
    have hpow : r ≤ r ^ (2 * j + 1) := Nat.le_self_pow (by omega) r
    omega
  rcases (Nat.Prime.eq_one_or_self_of_dvd h 2 h2) with h' | h'
  · omega
  · omega

theorem inner_square_of_prime_outer {u : ℕ} (hu : Odd u) (hp : (ArithmeticFunction.sigma 1 u).Prime) :
    IsSquare u := by
  obtain ⟨a,e,ha,he,rfl⟩ := sigma_prime_pow u hp
  have hao := hu.of_dvd_nat (dvd_pow_self a he.ne')
  obtain ⟨k,hk⟩ := even_exp a e ha hao hp
  exact ⟨a^k, by rw [hk, pow_add]⟩

lemma odd_block {b v : ℕ} (hb : b.Prime) (ho : Odd b) :
    Odd (ArithmeticFunction.sigma 1 (b^(2*v))) := by
  apply Nat.odd_iff.mpr
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hb, sum_pow_mod_two b ho]
  omega

lemma between_squares {n d : ℕ} (hlo : d^2 < n) (hhi : n < (d+1)^2) : ¬ IsSquare n := by
  rintro ⟨z, hz⟩
  rw [←pow_two] at hz
  rcases Nat.lt_or_ge d z with h | h
  · have hh := Nat.pow_le_pow_left (show d+1 ≤ z by omega) 2
    omega
  · have hh := Nat.pow_le_pow_left h 2
    omega

/-- For any odd prime b, the iterated sum at b² is composite. -/
theorem square_base {b : ℕ} (hb : b.Prime) (ho : Odd b) :
    ¬ (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (b^2))).Prime := by
  intro hp
  have h := inner_square_of_prime_outer (odd_block (v:=1) hb ho) hp
  have eval : ArithmeticFunction.sigma 1 (b^(2*1)) = b^2+b+1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hb]
    simp [Finset.sum_range_succ]; ring
  rw [eval] at h
  exact between_squares (d:=b) (by omega) (by have := hb.two_le; nlinarith) h

/-- For any odd prime b, the iterated sum at b⁴ is composite, including the exception b=3. -/
theorem fourth_base {b : ℕ} (hb : b.Prime) (ho : Odd b) :
    ¬ (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (b^4))).Prime := by
  intro hp
  have h := inner_square_of_prime_outer (odd_block (v:=2) hb ho) hp
  have eval : ArithmeticFunction.sigma 1 (b^(2*2)) = b^4+b^3+b^2+b+1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hb]
    simp [Finset.sum_range_succ]; ring
  by_cases he : b=3
  · subst b
    have hval : ArithmeticFunction.sigma 1 (3^4) = 11^2 := eval.trans (by decide)
    rw [hval, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at hp
    exact (by decide : ¬ (∑ i ∈ Finset.range (2+1), 11^i).Prime) hp
  rw [eval] at h
  obtain ⟨u,hu⟩ := ho
  have h2 := hb.two_le
  have hu2 : 2 ≤ u := by omega
  apply between_squares (d:=b^2+u) _ _ h
  · rw [hu]
    nlinarith [Nat.zero_le (u*u)]
  · have hh := Nat.mul_le_mul hu2 hu2
    rw [hu]
    nlinarith

end PrimeSigmaSmallPowers


namespace PrimeSigmaBound
def bound : ℕ := 2^61-1
def g (b v : ℕ) : ℕ := (b^(2*v+1)-1)/(b-1)
def digitRoot (v y : ℕ) : ℕ := if v=1 then y.sqrt else Nat.nthRoot (2*v) y

def cubeQuadratic (a : ℕ) : Bool :=
  let y := a^3
  let b := y.sqrt
  decide (a%2=0 ∨ a<3 ∨ b%2=0 ∨ b*b+b+1≠y)

def evenHigh (b : ℕ) : Bool :=
  decide (b%2=0 ∨ b<3) || (List.range 20).all (fun v =>
    decide (v<3 ∨ bound < b^(2*v)) || decide ((g b v).sqrt^2 ≠ g b v))

def cubeHigh (b : ℕ) : Bool :=
  decide (b%2=0 ∨ b<3) || (List.range 20).all (fun v =>
    decide (v<2 ∨ bound^3 < b^(8*v)) || decide ((Nat.nthRoot 3 (g b v))^3 ≠ g b v))

def oddHigh (a : ℕ) : Bool :=
  decide (a%2=0 ∨ a<3) || (List.range 39).all (fun j =>
    decide (j<5 ∨ j%2=0 ∨ bound<a^(j+1)) || (List.range 20).all (fun v =>
      decide (v=0 ∨ ¬(2*v+1 ∣ a-1)) ||
      let y:=a^j
      let b:=digitRoot v y
      decide (b%2=0 ∨ b<3 ∨ g b v≠y)))

def collision (b : ℕ) : Bool :=
  decide (b%2=0 ∨ b<3) || (List.range 20).all (fun v =>
    decide (v<2 ∨ 1518500249 < b^(2*v)) ||
    let a:=g b v
    decide (1518500249<a) || (List.range 20).all (fun w =>
      decide (w=0 ∨ ¬(2*w+1 ∣ a-1)) ||
      let c:=digitRoot w a
      decide (c=b ∨ c<3 ∨ c%2=0 ∨ g c w≠a)))

theorem extract {f : ℕ → Bool} {n x : ℕ} (h : (List.range n).all f=true) (hx : x<n) : f x=true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr hx)

end PrimeSigmaBound


namespace PrimeSigmaBound
open PrimeSigmaRepunit
open Finset

theorem g_eq {b : ℕ} (hb : 1<b) (v : ℕ) : g b v=rep b (2*v+1) := by
  have h := geom_id hb (2*v+1)
  have he : b^(2*v+1)-1 = (b-1)*rep b (2*v+1) := by omega
  unfold g
  rw [he,Nat.mul_div_cancel_left _ (by omega : 0<b-1)]

theorem sig_g {b : ℕ} (hb : b.Prime) (v : ℕ) : ArithmeticFunction.sigma 1 (b^(2*v))=g b v := by
  rw [g_eq hb.one_lt, ArithmeticFunction.sigma_one_apply_prime_pow hb]
  rfl

lemma rep_succ_left (b k : ℕ) : rep b (k+1)=b*rep b k+1 := by
  simpa [rep] using (geom_sum_succ (x:=b) (n:=k))

lemma rep_upper (b k : ℕ) (hb : 1<b) (hk : 2≤k) : rep b (k+1)<(b+1)^k := by
  obtain ⟨m,rfl⟩ : ∃ m, k=m+2 := ⟨k-2, by omega⟩
  induction m with
  | zero =>
    simp [rep, Finset.sum_range_succ]
    nlinarith
  | succ m ih =>
    have h := ih (by omega)
    have hpow : 1 < (b+1)^(m+2) := Nat.one_lt_pow (by omega) (by omega)
    change rep b (((m+2)+1)+1) < (b+1)^((m+2)+1)
    rw [rep_succ_left, pow_succ]
    nlinarith [Nat.mul_le_mul_left b h.le]

lemma pow_le_block {b : ℕ} (hb : 1<b) (v : ℕ) : b^(2*v) ≤ g b v := by
  rw [g_eq hb, rep_succ]
  omega

theorem digitRoot_eq {b v : ℕ} (hb : 1<b) (hv : 0<v) : digitRoot v (g b v)=b := by
  have hlo := pow_le_block hb v
  have hhi : g b v < (b+1)^(2*v) := g_eq hb v ▸ rep_upper b (2*v) hb (by omega)
  unfold digitRoot
  split_ifs with h
  · subst v
    exact (Nat.eq_sqrt'.mpr ⟨hlo,hhi⟩).symm
  · exact Nat.nthRoot_eq_of_le_of_lt hlo hhi

lemma degreeBound {b v : ℕ} (hb : 3≤b) (h : g b v ≤ bound) : v<20 := by
  by_contra! h'
  have h1 : 3^40 ≤ b^(2*v) := (Nat.pow_le_pow_left hb 40).trans
    (Nat.pow_le_pow_right (by omega : 0 < b) (by omega))
  have h2 := pow_le_block (by omega : 1<b) v
  have hh : bound<3^40 := by decide
  omega

lemma expBound {a j : ℕ} (ha : 3≤a) (h : a^j≤bound) : j<39 := by
  by_contra! h'
  have h1 : 3^39 ≤ a^j := (Nat.pow_le_pow_left ha 39).trans (Nat.pow_le_pow_right (by omega : 0<a) h')
  have hh : bound<3^39 := by decide
  omega

lemma limitBase {b k cap bound' : ℕ} (h : b^k ≤ bound') (hc : bound'<(cap+1)^k) : b≤cap := by
  by_contra! hb
  have hle := Nat.pow_le_pow_left (show cap+1≤b by omega) k
  omega

lemma valOne {b : ℕ} (hb : 1<b) : g b 1=b^2+b+1 := by
  rw [g_eq hb]; simp [rep, Finset.sum_range_succ]; ring
lemma valTwo {b : ℕ} (hb : 1<b) : g b 2=b^4+b^3+b^2+b+1 := by
  rw [g_eq hb]; simp [rep, Finset.sum_range_succ]; ring

lemma noSquareOne {b : ℕ} (hb : 1<b) : ¬ IsSquare (g b 1) := by
  rw [valOne hb]
  exact PrimeSigmaSmallPowers.between_squares (d:=b) (by omega) (by nlinarith)

lemma onlySquareTwo {b : ℕ} (hb : 3≤b) (ho : Odd b) (h : IsSquare (g b 2)) : b=3 := by
  by_contra he
  rw [valTwo (by omega)] at h
  obtain ⟨u,hu⟩ := ho
  have hu2 : 2≤u := by omega
  apply PrimeSigmaSmallPowers.between_squares (d:=b^2+u) _ _ h
  · rw [hu]
    nlinarith [Nat.zero_le (u*u)]
  · have hh := Nat.mul_le_mul hu2 hu2
    rw [hu]
    nlinarith

theorem primeEleven {a j : ℕ} (ha : a.Prime) (hj : 0<j) (h : g 3 2=a^j) : a=11 := by
  apply Nat.prime_eq_prime_of_dvd_pow ha (by decide : Nat.Prime 11) (m:=2)
  have hv : g 3 2=11^2 := by decide
  rw [←hv,h]
  exact dvd_pow_self _ hj.ne'

end PrimeSigmaBound


namespace PrimeSigmaBound
set_option maxRecDepth 6000
open PrimeSigmaRepunit

lemma bounded_proper {b v a j E : ℕ} (hb : b.Prime) (hbo : Odd b) (hv : 0<v)
    (ha : a.Prime) (hao : Odd a) (hj : 2≤j) (hje : j≤E) (hE : Even E)
    (hcap : a^E≤bound) (hg : g b v=a^j)
    (tabE : (List.range 1150).all evenHigh=true)
    (tabQ : (List.range 38968).all cubeQuadratic=true)
    (tabC : (List.range 2774).all cubeHigh=true)
    (tabO : (List.range 1150).all oddHigh=true) :
    b=3 ∧ v=2 ∧ a=11 := by
  have hb2 := hb.two_le
  have ha2 := ha.two_le
  have hbm := Nat.odd_iff.mp hbo
  have ham := Nat.odd_iff.mp hao
  have hb3 : 3≤b := by omega
  have ha3 : 3≤a := by omega
  have hgB : g b v≤bound := hg ▸ (Nat.pow_le_pow_right ha.pos hje).trans hcap
  have hbj := pow_le_block hb.one_lt v
  have hv20 := degreeBound hb3 hgB
  have repEq : rep b (2*v+1)=a^j := (g_eq hb.one_lt v).symm.trans hg
  rcases Nat.even_or_odd j with hjo | hjo
  · obtain ⟨k,hk⟩ := hjo
    have hsq : g b v=(a^k)^2 := by rw [hg,hk,pow_add,pow_two]
    have hs : IsSquare (g b v) := ⟨a^k, by simpa [pow_two] using hsq⟩
    by_cases h1 : v=1
    · subst v
      exact False.elim (noSquareOne hb.one_lt hs)
    by_cases h2 : v=2
    · subst v
      obtain rfl := onlySquareTwo hb3 hbo hs
      exact ⟨rfl,rfl,primeEleven ha (by omega) hg⟩
    have h6 : b^6≤bound := (Nat.pow_le_pow_right hb.pos (by omega : 6≤2*v)).trans (hbj.trans hgB)
    have hbsm := limitBase (cap:=1149) h6 (by decide)
    have entry := extract tabE (by omega : b<1150)
    simp only [evenHigh,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at entry
    rcases entry with h | entry
    · omega
    have ev := entry v (List.mem_range.mpr hv20)
    have hpow := hbj.trans hgB
    have hh : (g b v).sqrt^2=g b v := by rw [hsq,Nat.sqrt_eq']
    omega
  · have hem := Nat.even_iff.mp hE
    have hjm := Nat.odd_iff.mp hjo
    have hplus : j+1≤E := by omega
    have hjp : a^(j+1)≤bound := (Nat.pow_le_pow_right ha.pos hplus).trans hcap
    have hj39 := expBound ha3 (hg ▸ hgB : a^j≤bound)
    by_cases h3 : j=3
    · subst j
      by_cases h1 : v=1
      · subst v
        have hasm := limitBase (cap:=38967) hjp (by decide)
        have entry := extract tabQ (by omega : a<38968)
        have hroot : (a^3).sqrt=b := by
          change digitRoot 1 (a^3)=b
          rw [←hg]
          exact digitRoot_eq hb.one_lt (by decide)
        change decide (a%2=0 ∨ a<3 ∨ (a^3).sqrt%2=0 ∨
          (a^3).sqrt*(a^3).sqrt+(a^3).sqrt+1≠a^3)=true at entry
        have ev := of_decide_eq_true entry
        rw [hroot] at ev
        have he := (valOne hb.one_lt).symm.trans hg
        rw [pow_two] at he
        omega
      · have h4 := Nat.pow_le_pow_left (hg ▸ hbj : b^(2*v)≤a^3) 4
        have hc3 := Nat.pow_le_pow_left hjp 3
        have hcross : b^(8*v) ≤ bound^3 := by
          calc b^(8*v) = (b^(2*v))^4 := (show 8*v=(2*v)*4 by omega) ▸ pow_mul b (2*v) 4
               _ ≤ (a^3)^4 := h4
               _ = (a^(3+1))^3 := by ring
               _ ≤ _ := hc3
        have h16 := (Nat.pow_le_pow_right hb.pos (by omega : 16≤8*v)).trans hcross
        have hbsm := limitBase (cap:=2773) h16 (by decide)
        have entry := extract tabC (by omega : b<2774)
        simp only [cubeHigh,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at entry
        rcases entry with h|entry
        · omega
        have hh := entry v (List.mem_range.mpr hv20)
        have root : (Nat.nthRoot 3 (g b v))^3=g b v := by rw [hg,Nat.nthRoot_pow (by decide)]
        omega
    · have h5 : 5≤j := by omega
      have h6 := (Nat.pow_le_pow_right ha.pos (by omega : 6≤j+1)).trans hjp
      have hasm := limitBase (cap:=1149) h6 (by decide)
      have ent := extract tabO (by omega : a<1150)
      simp only [oddHigh,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ent
      rcases ent with h|ent
      · omega
      rcases ent j (List.mem_range.mpr hj39) with h|ent
      · omega
      have hvd := length_dvd hb.one_lt (by omega : 2≤2*v+1) ha hao repEq
      have hr : digitRoot v (a^j)=b := hg ▸ digitRoot_eq hb.one_lt hv
      have hh := ent v (List.mem_range.mpr hv20)
      simp only [hr] at hh
      omega

lemma unique_bounded {b c v w a : ℕ} (hb : b.Prime) (hc : c.Prime) (hbo : Odd b) (hco : Odd c)
    (hv : 0<v) (hw : 0<w) (ha : a.Prime) (hao : Odd a) (hcap : a^2≤bound)
    (hbv : g b v=a) (hcw : g c w=a) (tab : (List.range 198).all collision=true) : b=c := by
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hbm := Nat.odd_iff.mp hbo
  have hcm := Nat.odd_iff.mp hco
  have hasm := limitBase (cap:=1518500249) hcap (by decide)
  have hle : a≤bound := (Nat.le_self_pow (by decide : (2:ℕ)≠0) a).trans hcap
  have side : ∀ {u t i j : ℕ}, u.Prime → t.Prime → Odd u → Odd t → 2 ≤ i → 0<j →
      g u i=a → g t j=a → u=t := by
    intro u t i j hu ht huo hto hi hj hui htj
    have hu2 := hu.two_le
    have ht2 := ht.two_le
    have hum := Nat.odd_iff.mp huo
    have htm := Nat.odd_iff.mp hto
    have hu3 : 3≤u := by omega
    have ht3 : 3≤t := by omega
    have hpow := pow_le_block hu.one_lt i
    have h4 := (Nat.pow_le_pow_right hu.pos (by omega : 4≤2*i)).trans (hpow.trans (hui ▸ hasm))
    have hub := limitBase (bound':=1518500249) (cap:=197) h4 (by decide)
    have hient := degreeBound hu3 (hui ▸ hle)
    have hjent := degreeBound ht3 (htj ▸ hle)
    have entry := extract tab (by omega : u<198)
    simp only [collision,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at entry
    rcases entry with h|entry
    · omega
    have ev := entry i (List.mem_range.mpr hient)
    simp only [hui] at ev
    rcases ev with h | h | ev
    · omega
    · omega
    have repEq : rep t (2*j+1)=a^1 := (g_eq ht.one_lt j).symm.trans (by simpa using htj)
    have hd := length_dvd ht.one_lt (by omega : 2≤2*j+1) ha hao repEq
    have hr : digitRoot j a=t := htj ▸ digitRoot_eq ht.one_lt hj
    have eh := ev j (List.mem_range.mpr hjent)
    simp only [hr,htj] at eh
    omega
  by_cases hvi : 2≤v
  · exact side hb hc hbo hco hvi hw hbv hcw
  by_cases hwi : 2≤w
  · exact (side hc hb hco hbo hwi hv hcw hbv).symm
  have hv1 : v=1 := by omega
  have hw1 : w=1 := by omega
  subst v; subst w
  have h1 := digitRoot_eq hb.one_lt (by decide : 0<1)
  have h2 := digitRoot_eq hc.one_lt (by decide : 0<1)
  rw [hbv] at h1
  rw [hcw] at h2
  exact h1.symm.trans h2

end PrimeSigmaBound

namespace PrimeSigmaBound
set_option maxRecDepth 150000
set_option maxHeartbeats 4000000
theorem quadratic_table : (List.range 38968).all cubeQuadratic=true := by decide +kernel
theorem even_table : (List.range 1150).all evenHigh=true := by decide +kernel
theorem cube_table : (List.range 2774).all cubeHigh=true := by decide +kernel
theorem odd_table : (List.range 1150).all oddHigh=true := by decide +kernel
theorem collision_table : (List.range 198).all collision=true := by decide +kernel
end PrimeSigmaBound


namespace PrimeSigmaBound
open Finset

lemma block_ge13 {b v : ℕ} (hb : 3≤b) (hv : 0<v) : 13≤g b v := by
  rw [g_eq (by omega)]
  unfold PrimeSigmaRepunit.rep
  have hs : range 3 ⊆ range (2*v+1) := range_mono (by omega)
  have small : 13 ≤ ∑ i ∈ range 3, b^i := by
    simp [sum_range_succ]
    have hb2 := Nat.mul_le_mul hb hb
    nlinarith
  exact small.trans (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; exact Nat.zero_le _))

theorem classifyBound {a E : ℕ} (ha : a.Prime) (hao : Odd a) (he2 : 2≤E)
    (hE : Even E) (hcap : a^E≤bound) (x : ℕ) :
    Odd x → 1<x → ArithmeticFunction.sigma 1 (x^2) ∣ a^E →
    ∃ b v : ℕ, b.Prime ∧ Odd b ∧ 0<v ∧ x=b^v ∧
      (g b v=a ∨ (b=3 ∧ v=2 ∧ a=11)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro _ h; omega
  | prime_pow b v hb =>
    intro hodd hx hd
    have hv : 0<v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
    have hbo := hodd.of_dvd_nat (dvd_pow_self b hv.ne')
    have he : (b^v)^2=b^(2*v) := by rw [←pow_mul,Nat.mul_comm v 2]
    rw [he,sig_g hb] at hd
    obtain ⟨j,hjE,hg⟩ := (Nat.dvd_prime_pow ha).mp hd
    refine ⟨b,v,hb,hbo,hv,rfl,?_⟩
    have hb2:=hb.two_le
    have hm:=Nat.odd_iff.mp hbo
    have hbig:=block_ge13 (by omega : 3≤b) hv
    rcases j with _|j
    · rw [pow_zero] at hg; omega
    · cases j with
      | zero => exact Or.inl (by simpa using hg)
      | succ k => exact Or.inr (bounded_proper hb hbo hv ha hao (by omega) hjE hE hcap hg
          even_table quadratic_table cube_table odd_table)
  | coprime u v hu hv hcop ihu ihv =>
    intro ho _ hd
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcop.pow_left 2).pow_right 2)] at hd
    obtain ⟨hou,hov⟩ := Nat.odd_mul.mp ho
    obtain ⟨b,i,hb,hbo,hi,hui,hbv⟩ := ihu hou hu ((dvd_mul_right _ _).trans hd)
    obtain ⟨c,j,hc,hco,hj,hvj,hcv⟩ := ihv hov hv ((dvd_mul_left _ _).trans hd)
    have hne : b≠c := by
      rintro rfl
      exact hb.not_dvd_one (hcop ▸ Nat.dvd_gcd (hui ▸ dvd_pow_self b hi.ne') (hvj ▸ dvd_pow_self b hj.ne'))
    have hb2:=hb.two_le
    have hc2:=hc.two_le
    have hbm:=Nat.odd_iff.mp hbo
    have hcm:=Nat.odd_iff.mp hco
    have hbl:=block_ge13 (by omega : 3≤b) hi
    have hcl:=block_ge13 (by omega : 3≤c) hj
    exfalso
    rcases hbv with hbv | ⟨hb3,_,ha11⟩ <;> rcases hcv with hcv | ⟨hc3,_,ha11'⟩
    · exact hne (unique_bounded hb hc hbo hco hi hj ha hao ((Nat.pow_le_pow_right ha.pos he2).trans hcap)
        hbv hcv collision_table)
    · omega
    · omega
    · exact hne (hb3.trans hc3.symm)

lemma sigmaSquareOdd (x : ℕ) : Odd x → Odd (ArithmeticFunction.sigma 1 (x^2)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro h; exact False.elim ((by decide : ¬Odd (0:ℕ)) h)
  | prime_pow b v hb =>
    intro ho
    by_cases hz : v=0
    · simp [hz]
    have hbo := ho.of_dvd_nat (dvd_pow_self b hz)
    rw [←pow_mul, Nat.mul_comm v 2]
    exact PrimeSigmaSmallPowers.odd_block hb hbo
  | coprime u v _ _ hc ihu ihv =>
    intro ho
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left 2).pow_right 2)]
    exact (ihu (Nat.odd_mul.mp ho).1).mul (ihv (Nat.odd_mul.mp ho).2)

lemma self_le_sigma {n : ℕ} (hn : n≠0) : n≤ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

/-- The square-input case contributes no prime output up to and including 2^61-1. -/
theorem square_exclusion {x : ℕ} (hxo : Odd x) (hx : 1<x)
    (hcap : ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (x^2))≤bound) :
    ¬ (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (x^2))).Prime := by
  intro hp
  have hodd := sigmaSquareOdd x hxo
  obtain ⟨a,E,ha,hEpos,heq⟩ := PrimeSigmaSmallPowers.sigma_prime_pow _ hp
  have hao := hodd.of_dvd_nat (heq ▸ dvd_pow_self a hEpos.ne')
  have hEven := PrimeSigmaSmallPowers.even_exp a E ha hao (heq ▸ hp)
  have he := Nat.even_iff.mp hEven
  have hB := (self_le_sigma (Nat.ne_of_gt hodd.pos)).trans hcap
  rw [heq] at hB
  obtain ⟨b,v,hb,_,_,hxb,hcase⟩ := classifyBound ha hao (by omega) hEven hB x hxo hx (dvd_of_eq heq)
  rw [hxb, ←pow_mul, Nat.mul_comm v 2, sig_g hb] at hp
  rcases hcase with h | ⟨rfl,rfl,rfl⟩
  · rw [h] at hp
    have hv : ArithmeticFunction.sigma 1 a=a+1 := by
      simpa [sum_range_succ,Nat.add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) ha)
    rw [hv] at hp
    obtain ⟨k,hk⟩ := hao
    have hd : 2 ∣ a+1 := ⟨k+1, by omega⟩
    have hh := (Nat.dvd_prime hp).mp hd
    have h2 := ha.two_le
    omega
  · rw [show g 3 2=11^2 by decide,
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at hp
    exact (by decide : ¬(∑ i ∈ range (2+1), 11^i).Prime) hp

end PrimeSigmaBound

namespace PrimeSigmaFourth
open Finset PrimeSigmaBound PrimeSigmaMersenne

def firstFour : Finset (ℕ×ℕ) :=
  {(2,7),(28669,131071),(126961,524287),(500461553802019261,2305843009213693951)}

theorem exact_four (q p : ℕ) :
    (q.Prime ∧ p.Prime ∧ (∑ d ∈ (∑ y ∈ (2*q-1).divisors,y).divisors,d)=p ∧ p≤bound) ↔
      (q,p) ∈ firstFour := by
  constructor
  · rintro ⟨hq,hp,heq,hpB⟩
    have hn : ¬ IsSquare (2*q-1) := by
      rintro ⟨x,hx⟩
      have hx' : 2*q-1=x^2 := by simpa [pow_two] using hx
      have hq2 := hq.two_le
      have ho : Odd (2*q-1) := ⟨q-1,by omega⟩
      have hxo : Odd x := by rw [hx] at ho; exact (Nat.odd_mul.mp ho).1
      have hx1 : 1<x := by
        by_contra! h
        have h2:=Nat.pow_le_pow_left h 2
        omega
      have hv : ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (x^2))=p := by
        rw [←hx']; simpa only [ArithmeticFunction.sigma_one_apply] using heq
      exact square_exclusion hxo hx1 (hv ▸ hpB) (hv ▸ hp)
    have low : bound<2^144 := by decide
    have hw := PrimeSigmaFiniteResult.nonsquare_upper hq hp hn heq (hpB.trans_lt low)
    have filter : ∀ z ∈ witnesses, z.2≤bound → z∈firstFour := by decide +kernel
    exact filter (q,p) hw hpB
  · intro hf
    have lift : ∀ z∈firstFour, z∈witnesses ∧ z.2≤bound := by decide +kernel
    obtain ⟨hw,hB⟩ := lift (q,p) hf
    obtain ⟨hq,hp,_,hval,_⟩ := (PrimeSigmaFiniteResult.exact_nonsquare_pairs q p).mpr hw
    exact ⟨hq,hp,hval,hB⟩

def occurs (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ ∑ d ∈ (∑ y ∈ (2*q-1).divisors,y).divisors,d=p

lemma occurs_of_witness {q p : ℕ} (hw : q.Prime ∧ p.Prime ∧
    (∑ d ∈ (∑ y ∈ (2*q-1).divisors,y).divisors,d)=p) : occurs p := ⟨hw.2.1,q,hw.1,hw.2.2⟩

lemma occurs_small {p : ℕ} (hB : p≤bound) :
    occurs p ↔ p=7 ∨ p=131071 ∨ p=524287 ∨ p=2305843009213693951 := by
  constructor
  · rintro ⟨hp,q,hq,hv⟩
    have h := (exact_four q p).mp ⟨hq,hp,hv,hB⟩
    simp only [firstFour,mem_insert,mem_singleton,Prod.mk.injEq] at h
    omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact occurs_of_witness PrimeSigmaWitness.witness3
    · exact occurs_of_witness PrimeSigmaWitness.witness17
    · exact occurs_of_witness PrimeSigmaWitness.witness19
    · exact occurs_of_witness PrimeSigmaWitness.witness61

/-- With zero-based indexing, index three is the fourth term of OEIS A247791. -/
theorem fourth_term : Nat.nth occurs 3 = 2305843009213693951 := by
  classical
  have hw : occurs 2305843009213693951 := occurs_of_witness PrimeSigmaWitness.witness61
  have hcount : Nat.count occurs 2305843009213693951=3 := by
    rw [Nat.count_eq_card_filter_range]
    have he : (range 2305843009213693951).filter occurs=({7,131071,524287}:Finset ℕ) := by
      ext p
      simp only [mem_filter,mem_range,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hp,hocc⟩
        have hs := (occurs_small (show p≤bound by exact hp.le)).mp hocc
        omega
      · intro h
        rcases h with rfl|rfl|rfl
        · exact ⟨by decide,occurs_of_witness PrimeSigmaWitness.witness3⟩
        · exact ⟨by decide,occurs_of_witness PrimeSigmaWitness.witness17⟩
        · exact ⟨by decide,occurs_of_witness PrimeSigmaWitness.witness19⟩
    rw [he]
    decide
  rw [←hcount]
  exact Nat.nth_count hw

end PrimeSigmaFourth

namespace PrimeSigmaDyadic
open Finset

theorem dyadic_block (n a : ℕ) (ha : 0 < a) :
    (∑ d ∈ Ico a (a+a), n/d) ≤ n := by
  calc
    _ ≤ ∑ _d ∈ Ico a (a+a), n/a := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 ha
    _ = a*(n/a) := by simp
    _ ≤ n := Nat.mul_div_le n a

theorem reciprocal_sum (n k : ℕ) : (∑ d ∈ Ico 1 (2^k), n/d) ≤ k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < 2^k := by positivity
    have hs := Finset.sum_Ico_consecutive (fun d : ℕ => n/d) (show 1 ≤ 2^k by omega)
      (show 2^k ≤ 2^k+2^k by omega)
    rw [show 2^(k+1)=2^k+2^k by ring, ←hs, Nat.succ_mul]
    exact Nat.add_le_add ih (dyadic_block n _ hk)

theorem sigma_le {n k : ℕ} (hn : n < 2^k) : ArithmeticFunction.sigma 1 n ≤ k*n := by
  have hsub : n.divisors ⊆ Ico 1 (2^k) := by
    intro d hd
    exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1) hn⟩
  rw [ArithmeticFunction.sigma_one_apply, ←Nat.sum_div_divisors n (fun x : ℕ => x)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)).trans (reciprocal_sum n k)

theorem double_sigma_range {q : ℕ} (hq : q ≤ 2^127) :
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (2*q-1)) < 2^143 := by
  have hn : 2*q-1 < 2^128 := by omega
  have ha : ArithmeticFunction.sigma 1 (2*q-1) < 2^135 :=
    lt_of_le_of_lt (sigma_le hn) (Nat.mul_lt_mul_of_pos_left hn (by decide : 0<128))
  exact lt_of_le_of_lt (sigma_le ha)
    (lt_trans (Nat.mul_lt_mul_of_pos_left ha (by decide : 0<135)) (by decide))

end PrimeSigmaDyadic

namespace PrimeSigmaBound

lemma rep_ratio {b : ℕ} (hb : 3 ≤ b) (k : ℕ) :
    2 * PrimeSigmaRepunit.rep b (k+1) + 1 ≤ 3 * b^k := by
  induction k with
  | zero => simp [PrimeSigmaRepunit.rep]
  | succ k ih =>
    rw [rep_succ_left, pow_succ]
    nlinarith [Nat.mul_le_mul_left b ih]

lemma block_ratio {b : ℕ} (hb : 3≤b) (v : ℕ) : 2*g b v ≤ 3*(b^v)^2 := by
  rw [g_eq (by omega), ←pow_mul, Nat.mul_comm v 2]
  have := rep_ratio hb (2*v)
  omega

/-- Extract one complete prime-power block from the multiplicative divisor sum. -/
lemma exists_block (x : ℕ) : Odd x → 1<x →
    ∃ b i, b.Prime ∧ Odd b ∧ 0 < i ∧ b^i ∣ x ∧ g b i ∣ ArithmeticFunction.sigma 1 (x^2) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro _ h; omega
  | prime_pow b i hb =>
    intro ho hx
    have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
    refine ⟨b,i,hb,ho.of_dvd_nat (dvd_pow_self b hi.ne'),hi,dvd_rfl,?_⟩
    rw [←pow_mul, Nat.mul_comm i 2, sig_g hb]
  | coprime u v hu _ hcop ihu _ =>
    intro ho _
    obtain ⟨b,i,hb,hbo,hi,hd,hs⟩ := ihu (Nat.odd_mul.mp ho).1 hu
    refine ⟨b,i,hb,hbo,hi, hd.trans (dvd_mul_right _ _),?_⟩
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcop.pow_left 2).pow_right 2)]
    exact hs.trans (dvd_mul_right _ _)

lemma classify_block_with_neighbor {b i a j : ℕ}
    (hb : b.Prime) (hbo : Odd b) (hi : 0 < i) (ha : a.Prime) (hao : Odd a)
    (hcap : a^(j+1) ≤ bound) (heq : g b i = a^j) :
    g b i=a ∨ (b=3 ∧ i=2 ∧ a=11) := by
  have hb2:=hb.two_le
  have hbm:=Nat.odd_iff.mp hbo
  have h13:=block_ge13 (by omega : 3≤b) hi
  rcases j with _|j
  · simp only [pow_zero] at heq; omega
  · cases j with
    | zero => exact Or.inl (by simpa using heq)
    | succ k =>
      let j := k+2
      have hje : j ≤ j+j%2 := by omega
      have heven : Even (j+j%2) := Nat.even_iff.mpr (by omega)
      have hle : j+j%2 ≤ j+1 := by omega
      exact Or.inr (bounded_proper hb hbo hi ha hao (by omega) hje heven
        ((Nat.pow_le_pow_right ha.pos hle).trans hcap) heq
        even_table quadratic_table cube_table odd_table)

end PrimeSigmaBound

namespace PrimeSigmaBound
open Finset

lemma block_pair_impossible {u v a E : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hc : Nat.Coprime u v) (ho : Odd (u*v)) (ha : a.Prime) (hao : Odd a)
    (cap : 9*(u*v)^2 ≤ 4*bound)
    (eqn : ArithmeticFunction.sigma 1 ((u*v)^2)=a^E) : False := by
  obtain ⟨hou,hov⟩ := Nat.odd_mul.mp ho
  obtain ⟨b,i,hb,hbo,hi,db,gb⟩ := exists_block u hou hu
  obtain ⟨c,k,hc',hco,hk,dc,gc⟩ := exists_block v hov hv
  have hne : b ≠ c := by
    rintro rfl
    exact hb.not_dvd_one (hc ▸ Nat.dvd_gcd ((dvd_pow_self b hi.ne').trans db)
      ((dvd_pow_self b hk.ne').trans dc))
  have hbp:=hb.two_le
  have hcp:=hc'.two_le
  have hbmod:=Nat.odd_iff.mp hbo
  have hcmod:=Nat.odd_iff.mp hco
  have h3b : 3≤b := by omega
  have h3c : 3≤c := by omega
  have h13b := block_ge13 h3b hi
  have h13c := block_ge13 h3c hk
  have hpdiv := Nat.mul_dvd_mul db dc
  have hprod : b^i*c^k ≤ u*v := Nat.le_of_dvd (by positivity) hpdiv
  have hratio := Nat.mul_le_mul (block_ratio h3b i) (block_ratio h3c k)
  have hsize := Nat.pow_le_pow_left hprod 2
  have hcap : g b i*g c k ≤ bound := by nlinarith [hratio, hsize, cap]
  rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow_left 2).pow_right 2)] at eqn
  have hd : g b i*g c k ∣ a^E := eqn ▸ Nat.mul_dvd_mul gb gc
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow ha).mp ((dvd_mul_right _ _).trans hd : g b i ∣ a^E)
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow ha).mp ((dvd_mul_left _ _).trans hd : g c k ∣ a^E)
  have hjpos : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj; omega
  have hlpos : 0 < l := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hl; omega
  have aj : a ≤ g b i := hj ▸ Nat.le_self_pow hjpos.ne' a
  have al : a ≤ g c k := hl ▸ Nat.le_self_pow hlpos.ne' a
  have hbcap : a^(j+1) ≤ bound := by
    rw [pow_succ, ←hj]
    exact (Nat.mul_le_mul_left _ al).trans hcap
  have hccap : a^(l+1) ≤ bound := by
    rw [pow_succ, ←hl,Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ aj).trans hcap
  have haa : a^2 ≤ bound := by rw [pow_two]; exact (Nat.mul_le_mul aj al).trans hcap
  rcases classify_block_with_neighbor hb hbo hi ha hao hbcap hj with h | ⟨hb3,_,ha11⟩ <;>
    rcases classify_block_with_neighbor hc' hco hk ha hao hccap hl with h' | ⟨hc3,_,ha11'⟩
  · exact hne (unique_bounded hb hc' hbo hco hi hk ha hao haa h h' collision_table)
  · omega
  · omega
  · exact hne (hb3.trans hc3.symm)

lemma no_prime_from_bounded_inner {x : ℕ} (hxo : Odd x) (hx : 1<x)
    (hcap : ArithmeticFunction.sigma 1 (x^2) ≤ bound) :
    ¬ (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (x^2))).Prime := by
  intro hp
  have hodd := sigmaSquareOdd x hxo
  obtain ⟨a,E,ha,hEpos,heq⟩ := PrimeSigmaSmallPowers.sigma_prime_pow _ hp
  have hao := hodd.of_dvd_nat (heq ▸ dvd_pow_self a hEpos.ne')
  have hEven := PrimeSigmaSmallPowers.even_exp a E ha hao (heq ▸ hp)
  have he := Nat.even_iff.mp hEven
  obtain ⟨b,v,hb,_,_,hxb,hcase⟩ := classifyBound ha hao (by omega) hEven (heq ▸ hcap) x hxo hx (dvd_of_eq heq)
  rw [hxb, ←pow_mul, Nat.mul_comm v 2, sig_g hb] at hp
  rcases hcase with h | ⟨rfl,rfl,rfl⟩
  · rw [h] at hp
    have hv : ArithmeticFunction.sigma 1 a=a+1 := by
      simpa [sum_range_succ,Nat.add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) ha)
    rw [hv] at hp
    obtain ⟨k,hk⟩ := hao
    have hd : 2 ∣ a+1 := ⟨k+1, by omega⟩
    have hh := (Nat.dvd_prime hp).mp hd
    have h2 := ha.two_le
    omega
  · rw [show g 3 2=11^2 by decide,
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at hp
    exact (by decide : ¬(∑ i ∈ range (2+1), 11^i).Prime) hp

theorem no_square_input (x : ℕ) : Odd x → 1<x → 9*x^2 ≤ 4*bound →
    ¬ (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (x^2))).Prime := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro _ h; omega
  | prime_pow b i hb =>
    intro hxo hx hcap
    apply no_prime_from_bounded_inner hxo hx
    have hi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
    have hbo := hxo.of_dvd_nat (dvd_pow_self b hi.ne')
    have hb2:=hb.two_le
    have hbm:=Nat.odd_iff.mp hbo
    have hbd := block_ratio (by omega : 3≤b) i
    rw [←pow_mul, Nat.mul_comm i 2, sig_g hb]
    omega
  | coprime u v hu hv hcop _ _ =>
    intro ho _ hcap hp
    obtain ⟨a,E,ha,hpos,heq⟩ := PrimeSigmaSmallPowers.sigma_prime_pow _ hp
    have hao := (sigmaSquareOdd _ ho).of_dvd_nat (heq ▸ dvd_pow_self a hpos.ne')
    exact block_pair_impossible hu hv hcop ho ha hao hcap heq

end PrimeSigmaBound

namespace PrimeSigmaInputFourth
open Finset PrimeSigmaBound PrimeSigmaFourth

def inputLimit : ℕ := 500461553802019261
def value (q : ℕ) := ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (2*q-1))
def occurs (q : ℕ) : Prop := q.Prime ∧ (value q).Prime

theorem exact_four_input (q p : ℕ) :
    (q.Prime ∧ p.Prime ∧ value q = p ∧ q ≤ inputLimit) ↔ (q,p) ∈ firstFour := by
  constructor
  · rintro ⟨hq,hp,he,hL⟩
    have hrange : value q < 2^144 := by
      apply lt_trans (PrimeSigmaDyadic.double_sigma_range (q:=q)
        (hL.trans (by decide : inputLimit≤2^127))) (by decide)
    have hn : ¬IsSquare (2*q-1) := by
      rintro ⟨x,hx⟩
      have hs : 2*q-1=x^2 := by simpa [pow_two] using hx
      have hq2 := hq.two_le
      have ho : Odd (2*q-1) := ⟨q-1,by omega⟩
      have hxo : Odd x := by rw [hx] at ho; exact (Nat.odd_mul.mp ho).1
      have hx1 : 1<x := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      have cap : 9*x^2 ≤ 4*bound := by
        rw [←hs]
        have hfixed : 9*(2*inputLimit-1) ≤ 4*bound := by decide
        omega
      apply no_square_input x hxo hx1 cap
      simpa only [←hs, ←he, value] using hp
    have hsum : (∑ d ∈ (∑ e ∈ (2*q-1).divisors,e).divisors,d)=p := by
      simpa only [value, ArithmeticFunction.sigma_one_apply] using he
    have hw := PrimeSigmaFiniteResult.nonsquare_upper hq hp hn hsum (he ▸ hrange)
    have filter : ∀ z ∈ PrimeSigmaMersenne.witnesses, z.1 ≤ inputLimit → z ∈ firstFour := by decide +kernel
    exact filter (q,p) hw hL
  · intro hf
    obtain ⟨hq,hp,hv,_⟩ := (exact_four q p).2 hf
    refine ⟨hq,hp,?_,?_⟩
    · simpa only [value, ArithmeticFunction.sigma_one_apply] using hv
    · have h : ∀ z∈firstFour, z.1 ≤ inputLimit := by decide +kernel
      exact h (q,p) hf

lemma occurs_small {q : ℕ} (hL : q ≤ inputLimit) :
    occurs q ↔ q=2 ∨ q=28669 ∨ q=126961 ∨ q=500461553802019261 := by
  have relate : occurs q ↔ ∃ p, (q,p)∈firstFour := by
    constructor
    · rintro ⟨hq,hp⟩
      exact ⟨_,(exact_four_input q _).1 ⟨hq,hp,rfl,hL⟩⟩
    · rintro ⟨p,hp⟩
      obtain ⟨hq,hp,eqn,_⟩ := (exact_four_input q p).2 hp
      exact ⟨hq,eqn.symm ▸ hp⟩
  rw [relate]
  simp only [firstFour,mem_insert,mem_singleton,Prod.mk.injEq,exists_or,exists_and_left,exists_eq,and_true]

/-- Zero-based index 3 in the input-prime sequence OEIS A247790. -/
theorem fourth_input_term : Nat.nth occurs 3 = 500461553802019261 := by
  classical
  have hw : occurs 500461553802019261 := (occurs_small (by decide : 500461553802019261 ≤ inputLimit)).2 (by omega)
  have hc : Nat.count occurs 500461553802019261 = 3 := by
    rw [Nat.count_eq_card_filter_range]
    have he : (range 500461553802019261).filter occurs = ({2,28669,126961} : Finset ℕ) := by
      ext q
      simp only [mem_range,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hq,ho⟩
        have := (occurs_small (show q ≤ inputLimit from hq.le)).1 ho
        omega
      · intro h
        have hlt : q < 500461553802019261 := by omega
        exact ⟨hlt,(occurs_small (show q ≤ inputLimit from hlt.le)).2 (by omega)⟩
    rw [he]
    decide
  rw [←hc]
  exact Nat.nth_count hw

end PrimeSigmaInputFourth
