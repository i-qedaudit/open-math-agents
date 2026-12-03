import OMAReductions.R_opg_giugas_conjecture_on_primality_R1
import Mathlib

-- Reduction opg-giugas-conjecture-on-primality.R1.H2.R2 of the squarefree step
-- Credit: @i-qedaudit

/-!
# Completing a Giuga counterexample with its two largest primes

Write n=m*p*q, p<q, and let A=∑ m/r over prime divisors of m.
A hypothetical composite counterexample determines D=m*(floor(A/m)+1)-A.
Set x=Dp-m and y=Dq-m. The cofactor sum and the local Giuga and Korselt
conditions imply xy=m²-D, q-1 divides x and p-1 divides y.

The positive integer a=x/(q-1) satisfies a<D and
p-1 divides (D-1)(D+a). Furthermore a(q-1)(q+p)=Dp²-1 and
m=Dp-a(q-1). For fixed D, enumerate a and divisors of (D-1)(D+a);
the quadratic determines at most one q>p, and then m is fixed.
Oddness gives D=1 modulo 4. In the case a=1, n=q*(q*(q-1)+1).

Every prime factor in that boundary family has to be 1 modulo 3:
a prime divisor r of q²-q+1, other than 3, has 3 dividing r-1.
If q is 2 modulo 3, the family has both 3 and such an r, contrary
to Korselt. H1 asks for a failing local test when q is 1 modulo 3.
H2 concerns the remaining finite candidates at each deficit D. The
local prime inputs and the cofactor-sum divisibility use notes #816008
and #816019 by @joce. Related prior work includes G. Giuga (1950) and
F. Luca, C. Pomerance, and I. Shparlinski, On Giuga Numbers (2009).
-/

namespace OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R2
open Finset

-- uses note #816008
private theorem sum_omit_zero (m n e : ℕ) (hn : 0<n) (he : e ≠ 0) :
    (∑ j ∈ Icc 1 (n-1), (j : ZMod m)^e) = ∑ j ∈ range n, (j : ZMod m)^e := by
  have hs : Icc 1 (n-1) = (range n).erase 0 := by
    ext j
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  rw [hs]
  simpa only [Nat.cast_zero, zero_pow he, add_zero] using
    (sum_erase_add (range n) (fun j : ℕ => (j : ZMod m)^e) (mem_range.mpr hn))

private theorem sum_blocks (p m e : ℕ) :
    (∑ j ∈ range (p*m), (j : ZMod p)^e) = (m : ZMod p) * ∑ j ∈ range p, (j : ZMod p)^e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_succ,
      add_mul, one_mul]

private theorem one_block {p e : ℕ} [Fact p.Prime] (he : e ≠ 0) :
    (∑ j ∈ range p, (j : ZMod p)^e) = if (p-1) ∣ e then -1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [← sum_omit_zero p p e hp.pos he]
  have hi : Icc 1 (p-1) = Ico 1 p := by
    ext j
    simp only [mem_Icc,mem_Ico]
    have hp0 := hp.pos
    omega
  rw [hi]
  have hu : (∑ j ∈ Ico 1 p, (j : ZMod p)^e) = ∑ x : (ZMod p)ˣ, (x : ZMod p)^e := by
    classical
    refine sum_bij'
      (fun j hj => Units.mk0 (j : ZMod p) ?_) (fun u _ => (u : ZMod p).val)
      (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro hz
      obtain ⟨hj1,hjp⟩ := mem_Ico.mp hj
      have hd := (ZMod.natCast_eq_zero_iff j p).mp hz
      have := Nat.le_of_dvd hj1 hd
      omega
    · intro u _
      exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩
    · intro j hj
      simp [ZMod.val_cast_of_lt (mem_Ico.mp hj).2]
    · intro u _
      exact Units.ext (ZMod.natCast_zmod_val _)
  rw [hu, FiniteField.sum_pow_units, ZMod.card]

theorem factor_conditions {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (h : (∑ j ∈ Icc 1 (n-1), (j:ZMod n)^(n-1)) = -1) : (p-1) ∣ n-1 ∧ (n/p) % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < n := by omega
  have hne : n-1 ≠ 0 := by omega
  let f := ZMod.castHom hd (ZMod p)
  have hs := congrArg f h
  change f (∑ j ∈ Icc 1 (n-1), (j : ZMod n)^(n-1)) = f (-1) at hs
  simp only [map_sum,map_pow,map_natCast,map_neg,map_one] at hs
  rw [sum_omit_zero p n (n-1) hpos hne] at hs
  have hcount : n = p*(n/p) := (Nat.mul_div_cancel' hd).symm
  conv at hs => lhs; rw [show range n = range (p*(n/p)) from congrArg range hcount]
  rw [sum_blocks,one_block hne] at hs
  split_ifs at hs with hdiv
  · refine ⟨hdiv,?_⟩
    have hcast : ((n/p : ℕ) : ZMod p) = 1 := by linear_combination -hs
    have hmod := (ZMod.natCast_eq_natCast_iff' (n/p) 1 p).mp (by simpa using hcast)
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod
  · simp at hs


theorem even_solution {n : ℕ} (hn : 2 ≤ n) (he : Even n) (h : (∑ j ∈ Icc 1 (n-1), (j:ZMod n)^(n-1)) = -1) : n = 2 := by
  have hd : 2 ∣ n := even_iff_two_dvd.mp he
  have hmod := (factor_conditions hn Nat.prime_two hd h).2
  by_contra hn2
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n/2 ≠ 1 by omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hz := Nat.mod_eq_zero_of_dvd hpd
    omega
  have hpdiv : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd hd)
  have hpe := (factor_conditions hn hp hpdiv h).1
  have hodd := hp.odd_of_ne_two hp2
  obtain ⟨k,hk⟩ := hodd
  have htwo : 2 ∣ p-1 := ⟨k,by omega⟩
  have hz := Nat.mod_eq_zero_of_dvd (htwo.trans hpe)
  have hz' := Nat.mod_eq_zero_of_dvd hd
  omega

-- uses note #816019
theorem cofactor_sum {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n)
    (h : (∑ j ∈ Icc 1 (n-1), (j:ZMod n)^(n-1)) = -1) : ∃ z : ℕ, (∑ p ∈ n.primeFactors, n/p) = z*n+1 := by
  have hn0 : n ≠ 0 := by omega
  let P := n.primeFactors
  let s := ∑ p ∈ P, n/p
  have hloc : ∀ p ∈ P, p ∣ s-1 := by
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hmod := (factor_conditions hn hpp hpd h).2
    have hlocal : p ∣ n/p-1 := (show 1 ≡ n/p [MOD p] from by
      change 1 % p = (n/p) % p
      rw [Nat.mod_eq_of_lt hpp.one_lt,hmod]).dvd'
    have hnquot : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hpp.pos
    have hothers : p ∣ ∑ q ∈ P.erase p, n/q := by
      apply dvd_sum
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      have hprod : q*(n/q) = n := Nat.mul_div_cancel' hqd
      have hp' : p ∣ q*(n/q) := by rwa [hprod]
      exact (hpp.dvd_mul.mp hp').resolve_left (fun h =>
        hne (((Nat.dvd_prime hqp).mp h).resolve_left hpp.ne_one).symm)
    change p ∣ (∑ q ∈ P, n/q)-1
    rw [← sum_erase_add P (fun q => n/q) hp,Nat.add_sub_assoc hnquot]
    exact dvd_add hothers hlocal
  have hpair : (P : Set ℕ).Pairwise (Nat.Coprime.onFun id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  have hdvd : n ∣ s-1 := by
    have hL : P.lcm id ∣ s-1 := lcm_dvd hloc
    rw [lcm_eq_prod hpair] at hL
    simpa only [P,id_eq,Nat.prod_primeFactors_of_squarefree hsq] using hL

  have hpos : 1 ≤ s := by
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hquot := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    exact hquot.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (hp.mem_primeFactors hpd hn0))
  obtain ⟨z,hz⟩ := hdvd
  exact ⟨z, by change s = z*n+1; rw [Nat.mul_comm]; omega⟩

theorem cofactorSum_mul_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : ¬p∣m) :
    (∑ r ∈ (m*p).primeFactors, (m*p)/r : ℕ) = p*(∑ r ∈ m.primeFactors, m/r : ℕ)+m := by
  have hno : p ∉ m.primeFactors := by intro h; exact hpm (Nat.dvd_of_mem_primeFactors h)
  have hs : (m*p).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors]
    simp
  rw [hs, sum_insert hno, Nat.mul_div_cancel _ hp.pos, mul_sum, Nat.add_comm]
  apply congrArg (·+m)
  apply sum_congr rfl
  intro r hr
  rw [Nat.mul_comm m p, Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hr)]

/-- Once the cofactor m and its cofactor sum A are fixed, the two missing
primes lie on an explicitly determined factorization of a single integer. -/
theorem two_factor_arithmetic {m A p q z : ℤ} (hm : 1 ≤ m) (hp : 2 ≤ p) (hpq : p < q)
    (h : A*p*q+m*(p+q) = z*m*p*q+1)
    (hk₁ : p-1 ∣ m*p*q-1) (hk₂ : q-1 ∣ m*p*q-1) :
    let D := m*(A/m+1)-A
    let x := D*p-m
    let y := D*q-m
    z=A/m+1 ∧ 0 < D ∧ 0 < x ∧ x < y ∧ x*y=m^2-D ∧ q-1∣x ∧ p-1∣y := by
  let D := m*z-A
  have hmp : 0 < m*p-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hp)]
  have hmq : 0 < m*q-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ q-2 by omega)]
  have hmpos : 0 < m := by omega
  have hpp : 0 < p := by omega
  have hqp : 0 < q := by omega
  have hprod : 0 < p*q := mul_pos hpp hqp
  have hdiff : D*(p*q) = m*(p+q)-1 := by dsimp [D]; linear_combination -h
  have hD : 0 < D := (mul_pos_iff_of_pos_right hprod).mp (by rw [hdiff]; nlinarith)
  have hs : p+q < p*q := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ q-2 by omega)]
  have hDm : D < m := (mul_lt_mul_iff_left₀ hprod).mp (by rw [hdiff]; nlinarith [mul_lt_mul_of_pos_left hs hmpos])
  have hfloor : A/m=z-1 := (Int.ediv_eq_iff_of_pos hmpos).mpr ⟨by dsimp [D] at hDm; linarith,
    by dsimp [D] at hD; linarith⟩
  rw [show A/m+1=z by omega]
  change z=z ∧ 0 < D ∧ 0 < D*p-m ∧ D*p-m < D*q-m ∧
    (D*p-m)*(D*q-m)=m^2-D ∧ q-1 ∣ D*p-m ∧ p-1 ∣ D*q-m
  have hx : q*(D*p-m)=m*p-1 := by linear_combination hdiff
  have hy : p*(D*q-m)=m*q-1 := by linear_combination hdiff
  refine ⟨rfl,hD,?_,?_,?_,?_,?_⟩
  · exact (mul_pos_iff_of_pos_left hqp).mp (hx.symm ▸ hmp)
  · linarith [mul_lt_mul_of_pos_left hpq hD]
  · linear_combination D*hdiff
  · have hdiv : q-1 ∣ q*(D*p-m) := by
      rw [hx]
      rw [show m*p-1=(m*p*q-1)-(q-1)*(m*p) by ring]
      exact hk₂.sub (dvd_mul_right _ _)
    calc q-1 ∣ q*(D*p-m)-(q-1)*(D*p-m) := hdiv.sub (dvd_mul_right _ _)
         _ = D*p-m := by ring
  · have hdiv : p-1 ∣ p*(D*q-m) := by
      rw [hy]
      rw [show m*q-1=(m*p*q-1)-(p-1)*(m*q) by ring]
      exact hk₁.sub (dvd_mul_right _ _)
    calc p-1 ∣ p*(D*q-m)-(p-1)*(D*q-m) := hdiv.sub (dvd_mul_right _ _)
         _ = D*q-m := by ring

theorem two_prime_completion {m p q : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m)
    (hsq : Squarefree (m*p*q)) (h : (∑ j ∈ Icc 1 ((m*p*q)-1), (j:ZMod (m*p*q))^((m*p*q)-1)) = -1) :
    let A : ℤ := (∑ r ∈ m.primeFactors, m/r : ℕ)
    let D := (m:ℤ)*(A/(m:ℤ)+1)-A
    let x := D*(p:ℤ)-m
    let y := D*(q:ℤ)-m
    3 ≤ D ∧ (q:ℤ)-1 ≤ x ∧ x < y ∧ x*y=(m:ℤ)^2-D ∧
      (q:ℤ)-1 ∣ x ∧ (p:ℤ)-1 ∣ y := by
  have hmz : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hpz : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hpqz : (p:ℤ) < q := by exact_mod_cast hpq
  have hqmp : ¬ q ∣ m*p := by
    intro hh
    exact (hq.dvd_mul.mp hh).elim hqm (fun hh => (by have := Nat.le_of_dvd hp.pos hh; omega))
  have mppos : 0 < m*p := Nat.mul_pos hm hp.pos
  have hn : 2 ≤ m*p*q := by
    apply hq.two_le.trans
    exact (Nat.le_mul_of_pos_left q mppos)
  have hd : (∑ r ∈ (m*p*q).primeFactors, (m*p*q)/r : ℕ)=(∑ r ∈ m.primeFactors, m/r : ℕ)*p*q+m*(p+q) := by
    rw [cofactorSum_mul_prime mppos hq hqmp, cofactorSum_mul_prime hm hp hpm]
    ring
  obtain ⟨z,hz⟩ := cofactor_sum hn hsq h
  change (∑ r ∈ (m*p*q).primeFactors, (m*p*q)/r : ℕ) = z*(m*p*q)+1 at hz
  rw [hd] at hz
  have hpk := (factor_conditions hn hp ((dvd_mul_left p m).trans (dvd_mul_right (m*p) q)) h).1
  have hqk := (factor_conditions hn hq (dvd_mul_left q (m*p)) h).1
  have hnp : 1 ≤ p := hp.one_lt.le
  have hnq : 1 ≤ q := hq.one_lt.le
  have hn1 : 1 ≤ m*p*q := by omega
  have hpkz : (p:ℤ)-1 ∣ (m:ℤ)*p*q-1 := by
    have hh : ((p-1:ℕ):ℤ) ∣ ((m*p*q-1:ℕ):ℤ) := by exact_mod_cast hpk
    simpa only [Nat.cast_sub hnp, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_mul] using hh
  have hqkz : (q:ℤ)-1 ∣ (m:ℤ)*p*q-1 := by
    have hh : ((q-1:ℕ):ℤ) ∣ ((m*p*q-1:ℕ):ℤ) := by exact_mod_cast hqk
    simpa only [Nat.cast_sub hnq, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_mul] using hh
  have hzeq : ((∑ r ∈ m.primeFactors, m/r : ℕ):ℤ)*p*q+(m:ℤ)*(p+q) = (z:ℤ)*m*p*q+1 := by
    rw [mul_assoc (z:ℤ),mul_assoc (z:ℤ)]
    exact_mod_cast hz
  obtain ⟨_,hD,hx,hxy,hprod,hqd,hpd⟩ :=
    two_factor_arithmetic hmz hpz hpqz hzeq hpkz hqkz
  dsimp only at *
  let D := (m:ℤ)*(((∑ r ∈ m.primeFactors, m/r : ℕ):ℤ)/m+1)-(∑ r ∈ m.primeFactors, m/r : ℕ)
  let x := D*(p:ℤ)-m
  let y := D*(q:ℤ)-m
  change 0 < D at hD
  change 0 < x at hx
  change x < y at hxy
  change x*y=(m:ℤ)^2-D at hprod
  change (q:ℤ)-1 ∣ x at hqd
  change (p:ℤ)-1 ∣ y at hpd
  have hqx := Int.le_of_dvd hx hqd
  have hxm : x < m := by
    by_contra! hxM
    have hyM : (m:ℤ) ≤ y := hxM.trans hxy.le
    have hh := mul_le_mul hxM hyM (by omega : (0:ℤ) ≤ m) hx.le
    nlinarith
  refine ⟨?_, hqx,hxy,hprod,hqd,hpd⟩
  change 3 ≤ D
  by_contra! hsmall
  have htwo : D*(p:ℤ) ≤ 2*(p:ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
  dsimp only [x] at hqx hxm
  omega


/-- Fixed D bounds the possible completions independently of the size of m.
The polynomial relation then determines q for fixed D, a and p. -/
theorem divisor_parameters {D m p q : ℤ} (hD : 3 ≤ D) (hm : 0 < m)
    (hp : 2 ≤ p) (hpq : p < q)
    (hf : (D*p-m)*(D*q-m) = m^2-D)
    (hx : 0 < D*p-m) (hqx : q-1 ∣ D*p-m) (hpy : p-1 ∣ D*q-m)
    (hk : p-1 ∣ m*p*q-1) :
    ∃ a : ℤ, 1 ≤ a ∧ a < D ∧ D*p-m = a*(q-1) ∧ p-1 ∣ (D-1)*(D+a) ∧
      a*(q-1)*(q+p)=D*p^2-1 ∧
      p ≤ 1+(D-1)*(2*D-1) ∧ m ≤ (D-1)*p ∧ q ≤ m := by
  obtain ⟨a,ha⟩ := hqx
  obtain ⟨b,hb⟩ := hpy
  obtain ⟨k,hk⟩ := hk
  have hi : 0 < q-1 := by omega
  have ha0 : 0 < a := (mul_pos_iff_of_pos_left hi).mp (ha ▸ hx)
  have haD : a < D := by
    by_contra! hle
    have hle' := mul_le_mul_of_nonneg_left hle hi.le
    have hpp : p ≤ q-1 := by omega
    have hpp' := mul_le_mul_of_nonneg_left hpp (show 0 ≤ D by omega)
    nlinarith
  have eq₁ : (D+a)*(q-1)=(p-1)*(b+D) := by linear_combination hb-ha
  have eq₂ : D*q^2-1=(p-1)*(q*b+k-m*q) := by linear_combination q*hb+hk
  have dvd : p-1 ∣ (D-1)*(D+a) := by
    refine ⟨(D+a)*(q*b+k-m*q)-D*(q+1)*(b+D), ?_⟩
    linear_combination (D+a)*eq₂ - D*(q+1)*eq₁
  have eq₃ : D*(D*p*q-m*(p+q)+1)=0 := by linear_combination hf
  have cert := (mul_eq_zero.mp eq₃).resolve_left (by omega)
  have hA : 1 ≤ a := by omega
  have had : (q-1) ≤ D*p-m := by
    rw [ha]
    simpa using (mul_le_mul_of_nonneg_left hA hi.le)
  have hm1 : m ≤ (D-1)*p := by nlinarith
  have hpos : 0 < (D-1)*(D+a) := mul_pos (by omega) (by omega)
  have hP := Int.le_of_dvd hpos dvd
  have hupper := mul_le_mul_of_nonneg_left (show D+a ≤ 2*D-1 by omega) (show 0 ≤ D-1 by omega)
  have hy : D*p-m < D*q-m := by linarith [mul_lt_mul_of_pos_left hpq (show 0 < D by omega)]
  have xm : D*p-m < m := by
    by_contra! h
    have hh := mul_le_mul h (h.trans hy.le) hm.le hx.le
    nlinarith
  refine ⟨a,hA,haD,ha.trans (mul_comm _ _),dvd,?_,by omega,hm1,by omega⟩
  linear_combination -(p+q)*ha + cert


theorem squarefree_two_primes {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) (hcomp : ¬n.Prime) :
    ∃ m p q : ℕ, 0 < m ∧ p.Prime ∧ q.Prime ∧ p < q ∧ (¬p∣m) ∧ (¬q∣m) ∧ n=m*p*q ∧
      (∀ r ∈ m.primeFactors, r<p) ∧ ∀ r ∈ n.primeFactors, r≤q := by
  have N := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
  let q := n.primeFactors.max' N
  have hqn : q ∈ n.primeFactors := n.primeFactors.max'_mem N
  have hq := Nat.prime_of_mem_primeFactors hqn
  obtain ⟨t,ht⟩ := Nat.dvd_of_mem_primeFactors hqn
  have htpos : 1 < t := by
    by_contra! hh
    interval_cases t
    · simp at ht
      omega
    · exact hcomp ((by simpa using ht : n=q) ▸ hq)
  have T := Nat.nonempty_primeFactors.mpr htpos
  let p := t.primeFactors.max' T
  have hpt : p ∈ t.primeFactors := t.primeFactors.max'_mem T
  have hp := Nat.prime_of_mem_primeFactors hpt
  obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hpt
  have decomp : n=m*p*q := by rw [ht,hm]; ring
  have npp := Nat.squarefree_iff_prime_squarefree.mp hsq p hp
  have nqq := Nat.squarefree_iff_prime_squarefree.mp hsq q hq
  have hpnq : p ≠ q := by
    intro heq
    apply npp
    refine ⟨m, ?_⟩
    rw [decomp, ← heq]
    ring
  have hpn : p ∣ n := by rw [decomp]; exact (dvd_mul_left p m).trans (dvd_mul_right (m*p) q)
  have hpq : p < q := lt_of_le_of_ne (n.primeFactors.le_max' p
    (hp.mem_primeFactors hpn (by omega))) hpnq
  have hmpos : 0 < m := by
    by_contra! hz
    have hm0 : m=0 := by omega
    simp [hm0] at decomp
    omega
  have hpm : ¬p∣m := by
    rintro ⟨a,ha⟩
    apply npp
    exact ⟨a*q,by rw [decomp,ha]; ring⟩
  have hqm : ¬q∣m := by
    rintro ⟨a,ha⟩
    apply nqq
    exact ⟨a*p,by rw [decomp,ha]; ring⟩
  refine ⟨m,p,q,hmpos,hp,hq,hpq,hpm,hqm,decomp,?_,fun r hr => n.primeFactors.le_max' r hr⟩
  intro r hr
  have hrm := Nat.dvd_of_mem_primeFactors hr
  have hrt : r ∣ t := by rw [hm]; exact hrm.trans (dvd_mul_left m p)
  exact lt_of_le_of_ne (t.primeFactors.le_max' r
    ((Nat.prime_of_mem_primeFactors hr).mem_primeFactors hrt (by omega)))
    (fun h => hpm (h ▸ hrm))

theorem odd_deficit {m p q D x y : ℤ} (hm : Odd m) (hp : Odd p) (hq : Odd q)
    (hx : q-1 ∣ x) (hy : p-1 ∣ y) (hf : x*y=m^2-D) :
    D%4=1 := by
  obtain ⟨s,hs⟩ := hm
  obtain ⟨t,ht⟩ := hp
  obtain ⟨u,hu⟩ := hq
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rw [hs,ha,hb,ht,hu] at hf
  have he : D=4*(s^2+s-u*t*a*b)+1 := by linear_combination hf
  omega

/-- Primes that divide the sixth cyclotomic polynomial at q. -/
theorem cyclotomic_three {q r : ℕ} (hq : 1≤q) (hr : r.Prime)
    (hd : r ∣ q*(q-1)+1) (h3 : r≠3) : 3 ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let y : ZMod r := -(q:ZMod r)
  have hz := (ZMod.natCast_eq_zero_iff (q*(q-1)+1) r).mpr hd
  push_cast [Nat.cast_sub hq] at hz
  have hpoly : y^2+y+1=0 := by dsimp [y]; linear_combination hz
  have hcube : y^3=1 := by linear_combination (y-1)*hpoly
  have hy0 : y≠0 := by intro h; simp [h] at hcube
  have hy1 : y≠1 := by
    intro h
    have hzero : ((3:ℕ):ZMod r)=0 := by rw [h] at hpoly; linear_combination hpoly
    have hd3 := (ZMod.natCast_eq_zero_iff 3 r).mp hzero
    exact ((Nat.dvd_prime Nat.prime_three).mp hd3).elim hr.ne_one h3
  rw [← orderOf_eq_prime hcube hy1]
  exact ZMod.orderOf_dvd_card_sub_one hy0

/-- Korselt's necessary condition forces every prime in this family to be 1 mod 3. -/
theorem boundary_residue {q : ℕ} (hq : q.Prime) (hq5 : 5≤q)
    (h : ∀ r ∈ (q*(q*(q-1)+1)).primeFactors, r-1 ∣ q*(q*(q-1)+1)-1) :
    q%3=1 ∧ ∀ r ∈ (q*(q*(q-1)+1)).primeFactors, r%3=1 := by
  have hn : 0<q*(q*(q-1)+1) := Nat.mul_pos hq.pos (by omega)
  have hq3 : ¬ 3 ∣ q := by
    intro hd
    have := (Nat.dvd_prime hq).mp hd
    omega
  have q1 : q%3=1 := by
    by_contra! bad
    have eq : q=3*(q/3)+2 := by omega
    let t := q/3
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hv : q*(q-1)+1=3*(3*t*(t+1)+1) := by
      change q*(q-1)+1=3*(3*(q/3)*(q/3+1)+1)
      nth_rw 1 [eq]
      rw [show q-1=3*(q/3)+1 by omega]
      ring
    have hpos : 1<3*t*(t+1)+1 := by
      have pos : 0<3*t*(t+1) := by positivity
      omega
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : 3*t*(t+1)+1 ≠ 1)
    have hr3 : r≠3 := by
      intro e
      obtain ⟨u,hu⟩ := e ▸ hd
      rw [show 3*t*(t+1)=3*(t*(t+1)) by ring] at hu
      omega
    have hdM : r∣q*(q-1)+1 := by rw [hv]; exact hd.trans (dvd_mul_left _ 3)
    have hdN : r∣q*(q*(q-1)+1) := hdM.trans (dvd_mul_left _ q)
    have hk := (cyclotomic_three (by omega) hr hdM hr3).trans
      (h r (hr.mem_primeFactors hdN hn.ne'))
    have h3n : 3 ∣ q*(q*(q-1)+1) := by rw [hv]; exact (dvd_mul_right 3 _).mul_left q
    omega
  refine ⟨q1,?_⟩
  intro r hr
  have prime := Nat.prime_of_mem_primeFactors hr
  rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr) with hd | hd
  · rcases (Nat.dvd_prime hq).mp hd with h1|he
    · exact (prime.ne_one h1).elim
    · simpa [he] using q1
  · have hr3 : r≠3 := by
      intro he
      have hz := Nat.mod_eq_zero_of_dvd (he ▸ hd)
      have qM : (q-1)%3=0 := by omega
      rw [Nat.add_mod, Nat.mul_mod, q1, qM] at hz
      norm_num at hz
    have := cyclotomic_three (by omega) prime hd hr3
    have := prime.two_le
    omega

/-- The smallest positive local multiplier for the largest prime q. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → q%3=1 →
    let N := q*(q*(q-1)+1)
    Squarefree N → (∀ r ∈ N.primeFactors, r≤q) →
    ∃ r ∈ N.primeFactors, (¬ r-1 ∣ N-1) ∨ (N/r)%r ≠ 1

/-- At each remaining deficit the possible a, p, q and m are explicitly bounded. -/
def H2 : Prop :=
  ∀ (m p q : ℕ) (a : ℤ), 0 < m → p.Prime → q.Prime → p<q →
    (∀ r ∈ m.primeFactors, r<p) →
    let A : ℤ := (∑ r ∈ m.primeFactors, m/r : ℕ)
    let D := (m:ℤ)*(A/(m:ℤ)+1)-A
    let N := m*p*q
    Squarefree N → 5 ≤ D → D%4=1 → 2≤a → a<D → IsCoprime a D →
    D*(p:ℤ)-m = a*((q:ℤ)-1) →
    ((p:ℤ)-1 ∣ D*q-m) → ((p:ℤ)-1 ∣ (D-1)*(D+a)) →
    a*((q:ℤ)-1)*((q:ℤ)+p) = D*(p:ℤ)^2-1 →
    ((p:ℤ) ≤ 1+(D-1)*(2*D-1)) → ((m:ℤ) ≤ (D-1)*p) → (q ≤ m) →
    ∃ r ∈ N.primeFactors, (¬ r-1 ∣ N-1) ∨ (N/r)%r ≠ 1

theorem main : H1 → H2 → OMA.R_opg_giugas_conjecture_on_primality_R1.H2 := by
  intro hboundary hinner n hn hsq h
  by_contra hcomp
  obtain ⟨m,p,q,hm,hp,hq,hpq,hpm,hqm,hnprod,hsmall,hlarge⟩ := squarefree_two_primes hn hsq hcomp
  have nodiv : ∀ r ∈ n.primeFactors, (r-1 ∣ n-1) ∧ (n/r)%r=1 := by
    intro r hr
    exact factor_conditions hn (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr) h
  have noWitness : ¬ ∃ r ∈ n.primeFactors, (¬ r-1 ∣ n-1) ∨ (n/r)%r≠1 := by
    rintro ⟨r,hr,hbad⟩
    rcases nodiv r hr with ⟨h₁,h₂⟩
    exact hbad.elim (fun h => h h₁) (fun h => h h₂)
  have oddn : Odd n := Nat.not_even_iff_odd.mp (fun he =>
    hcomp ((even_solution hn he h) ▸ Nat.prime_two))
  have ⟨hmpodd,hqodd⟩ := Nat.odd_mul.mp (hnprod ▸ oddn)
  have ⟨hmodd,hpodd⟩ := Nat.odd_mul.mp hmpodd
  have h₁ := two_prime_completion hm hp hq hpq hpm hqm (hnprod ▸ hsq) (hnprod ▸ h)
  let A : ℤ := (∑ r ∈ m.primeFactors, m/r : ℕ)
  let D := (m:ℤ)*(A/(m:ℤ)+1)-A
  change 3 ≤ D ∧ (q:ℤ)-1 ≤ D*p-m ∧ D*p-m < D*q-m ∧
    (D*p-m)*(D*q-m)=(m:ℤ)^2-D ∧ (q:ℤ)-1 ∣ D*p-m ∧ (p:ℤ)-1 ∣ D*q-m at h₁
  obtain ⟨hD,hx,hxy,hprod,hqd,hpd⟩ := h₁
  have mod4 := odd_deficit (m:=(m:ℤ)) (p:=(p:ℤ)) (q:=(q:ℤ))
    (by exact_mod_cast hmodd) (by exact_mod_cast hpodd) (by exact_mod_cast hqodd) hqd hpd hprod
  have hp2 := hp.two_le
  have hq5 : 5 ≤ q := by
    obtain ⟨i,hi⟩ := hpodd
    obtain ⟨j,hj⟩ := hqodd
    omega
  have hpk := (nodiv p (hp.mem_primeFactors (hnprod ▸
    ((dvd_mul_left p m).trans (dvd_mul_right (m*p) q))) (by omega))).1
  rw [hnprod] at hpk
  have hn1 : 1 ≤ m*p*q := by omega
  have hpk' : ((p-1:ℕ):ℤ) ∣ ((m*p*q-1:ℕ):ℤ) := by exact_mod_cast hpk
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_mul, Nat.cast_mul] at hpk'
  obtain ⟨a,ha,haD,hmEq,hdiv,hquad,hpB,hmB,hqB⟩ := divisor_parameters hD
    (show (0:ℤ) < m by exact_mod_cast hm) (show (2:ℤ) ≤ p by exact_mod_cast hp2)
    (show (p:ℤ)<q by exact_mod_cast hpq) hprod (by omega) hqd hpd hpk'
  by_cases hA : a=1
  · have hcross : (m:ℤ)*p = 1+a*(q:ℤ)*(q-1) := by linear_combination -(p:ℤ)*hmEq - hquad
    rw [hA,one_mul,add_comm] at hcross
    have hqpred : (((q-1:ℕ):ℤ))=(q:ℤ)-1 := Nat.cast_sub hq.one_lt.le
    rw [← hqpred] at hcross
    have hnq : m*p=q*(q-1)+1 := by exact_mod_cast hcross
    have form : n=q*(q*(q-1)+1) := by rw [hnprod,hnq,Nat.mul_comm]
    have tests : ∀ r ∈ (q*(q*(q-1)+1)).primeFactors, r-1 ∣ q*(q*(q-1)+1)-1 := by
      rw [← form]
      exact fun r hr => (nodiv r hr).1
    exact noWitness (form ▸ hboundary q hq hq5 (boundary_residue hq hq5 tests).1
      (form ▸ hsq) (form ▸ hlarge))
  · have hcop : IsCoprime a D :=
      ⟨-((q:ℤ)-1)*((q:ℤ)+p),(p:ℤ)^2,by linear_combination -hquad⟩
    exact noWitness (hnprod ▸ hinner m p q a hm hp hq hpq hsmall (hnprod ▸ hsq)
      (by change 5 ≤ D; omega) mod4 (by omega) haD hcop hmEq hpd hdiv hquad hpB hmB
      (by exact_mod_cast hqB))

end OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R2
