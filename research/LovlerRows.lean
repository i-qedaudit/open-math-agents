import OMAStatements.S_oeis_a327263

/-!
# The fourth row of OEIS A327263

The fourth row is OEIS A327261. Its even entries and its odd entries admit
separate prime factorizations. These identify every consecutive even pair
beyond the initial entries in terms of Sophie Germain primes. A five-term run
with center greater than 5 must have center 237 modulo 240 (OEIS A345357).

The import is the unchanged project statement statements/oeis-a327263.lean,
compiled under the module name OMAStatements.S_oeis_a327263 as in the
project checker. Only its definitions of offset, U, and Row are used.
-/

namespace LovlerRows

open OMA.S_oeis_a327263

private theorem even_even (i a b : ℕ) : U i (2*a) (2*b) = 2*(i*a*b) := by
  simp [U,offset]; ring

private theorem even_odd (i a b : ℕ) : U i (2*a) (2*b+1) = 2*(a*(i*b+1)) := by
  have h : (2*b+1)/2=b := by omega
  simp [U,offset,h]; ring

private theorem odd_even (i a b : ℕ) : U i (2*a+1) (2*b) = 2*(b*(i*a+1)) := by
  have h : (2*a+1)/2=a := by omega
  simp [U,offset,h]; ring

private theorem odd_odd (i a b : ℕ) :
    U i (2*a+1) (2*b+1) = 2*(i*a*b+a+b)+1 := by
  have l : (2*a+1)/2=a := by omega
  have r : (2*b+1)/2=b := by omega
  simp [U,offset,l,r]
  rw [show 2*i*a*b=2*(i*a*b) by ring]
  omega

/-- Parity in the table excludes precisely two kinds of factors of a half-value.
This general parity criterion was also obtained for A327263 in the project's
December 2, 2026 desk notes by @sakura-s191. -/
theorem even_criterion {i m : ℕ} (hm : 0 < m) : Row i (2*m) ↔
    (¬ i ∣ m) ∧ ∀ b : ℕ, 0 < b → ¬ (i*b+1) ∣ m := by
  constructor
  · rintro ⟨_,missing⟩
    constructor
    · rintro ⟨t,ht⟩
      have tp : 0 < t := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at ht; omega
      apply missing
      exact ⟨2*1,2*t,by decide,by omega,by rw [even_even,ht,mul_one]⟩
    · intro b bp
      rintro ⟨a,ha⟩
      have ap : 0 < a := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at ha; omega
      apply missing
      exact ⟨2*a,2*b+1,by omega,by omega,by rw [even_odd,ha,Nat.mul_comm a]⟩
  · rintro ⟨nd,none⟩
    refine ⟨by omega,?_⟩
    rintro ⟨x,y,xp,yp,h⟩
    obtain ⟨a,rfl|rfl⟩ := Nat.even_or_odd' x <;> obtain ⟨b,rfl|rfl⟩ := Nat.even_or_odd' y
    · rw [even_even] at h
      exact nd ⟨a*b,by rw [←Nat.mul_assoc]; omega⟩
    · rw [even_odd] at h
      exact none b (by omega) ⟨a,by rw [Nat.mul_comm (i*b+1) a]; omega⟩
    · rw [odd_even] at h
      exact none a (by omega) ⟨b,by rw [Nat.mul_comm (i*a+1) b]; omega⟩
    · rw [odd_odd] at h
      omega

/-- Odd outputs factor after the affine change of variable k ↦ i k + 1. -/
theorem odd_criterion {i k : ℕ} (ip : 0 < i) (kp : 0 < k) : Row i (2*k+1) ↔
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ i*k+1=(i*a+1)*(i*b+1) := by
  have ident (a b : ℕ) : (i*a+1)*(i*b+1) = i*(i*a*b+a+b)+1 := by ring
  constructor
  · rintro ⟨_,missing⟩ ⟨a,b,ap,bp,eqn⟩
    rw [ident] at eqn
    have eq : k=i*a*b+a+b := Nat.eq_of_mul_eq_mul_left ip (by omega)
    exact missing ⟨2*a+1,2*b+1,by omega,by omega,by rw [odd_odd,eq]⟩
  · intro no
    refine ⟨by omega,?_⟩
    rintro ⟨x,y,xp,yp,h⟩
    obtain ⟨a,rfl|rfl⟩ := Nat.even_or_odd' x <;> obtain ⟨b,rfl|rfl⟩ := Nat.even_or_odd' y
    · rw [even_even] at h; omega
    · rw [even_odd] at h; omega
    · rw [odd_even] at h; omega
    · rw [odd_odd] at h
      have eq : k=i*a*b+a+b := by omega
      exact no ⟨a,b,by omega,by omega,by rw [ident,eq]⟩

/-- All divisors congruent to 1 modulo 4 are trivial. -/
private def Clean (m : ℕ) : Prop := ∀ d : ℕ, d ∣ m → d%4=1 → d=1

private theorem clean_four (m : ℕ) : Clean m ↔
    ∀ b : ℕ, 0 < b → ¬(4*b+1) ∣ m := by
  constructor
  · intro h b bp dvd
    have e := h (4*b+1) dvd (by omega)
    omega
  · intro h d dvd rem
    by_contra ne
    have b : 0 < d/4 := by omega
    exact h (d/4) b (by rwa [show 4*(d/4)+1=d by omega])

private theorem clean_of_divisor {m d : ℕ} (h : Clean m) (dvd : d ∣ m) : Clean d :=
  fun e he re => h e (he.trans dvd) re

private theorem odd_factor {u v : ℕ} (hm : (u*v)%2=1) : u%2=1 ∧ v%2=1 := by
  rw [Nat.mul_mod] at hm
  constructor <;> by_contra! h
  · have z : u%2=0 := by omega
    simp [z] at hm
  · have z : v%2=0 := by omega
    simp [z] at hm

private theorem clean_odd {m : ℕ} (odd : m%2=1) (h : Clean m) :
    m=1 ∨ (m.Prime ∧ m%4=3) := by
  by_cases one : m=1
  · exact Or.inl one
  have mod3 : m%4=3 := by
    have no : m%4≠1 := fun rem => one (h m (dvd_refl m) rem)
    omega
  refine Or.inr ⟨?_,mod3⟩
  by_contra np
  obtain ⟨d,e,dp,ep,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp np
  have dn : d≠1 := by rintro rfl; simp at eq; omega
  have en : e≠1 := by rintro rfl; simp at eq; omega
  have du : d ∣ m := ⟨e,eq.symm⟩
  have eu : e ∣ m := ⟨d,by rw [←eq,Nat.mul_comm]⟩
  obtain ⟨od,oe⟩ := odd_factor (u:=d) (v:=e) (by rwa [eq])
  have rd : d%4=3 := by
    have nd : d%4≠1 := fun r => dn (h d du r)
    omega
  have re : e%4=3 := by
    have ne : e%4≠1 := fun r => en (h e eu r)
    omega
  rw [←eq,Nat.mul_mod,rd,re] at mod3
  contradiction

private theorem clean_prime {p : ℕ} (hp : p.Prime) (r : p%4=3) : Clean p := by
  intro d hd rem
  rcases hp.eq_one_or_self_of_dvd d hd with e | e
  · exact e
  · omega

private theorem clean_twice (m : ℕ) : Clean (2*m) ↔ Clean m := by
  constructor
  · exact fun h => clean_of_divisor h (dvd_mul_left m 2)
  · intro h d dvd rem
    have od : Odd d := Nat.odd_iff.mpr (by omega)
    exact h d (od.coprime_two_right.dvd_of_dvd_mul_left dvd) rem

private theorem clean_one : Clean 1 := fun _ h _ => Nat.dvd_one.mp h

/-- Primes congruent to 3 modulo 4. -/
def ThreePrime (p : ℕ) : Prop := p.Prime ∧ p%4=3

/-- The even entries of A327261 are 2, 4, and 2p and 4p for primes p ≡ 3 mod 4. -/
theorem even_four {m : ℕ} (mp : 0 < m) : Row 4 (2*m) ↔
    m=1 ∨ m=2 ∨ ThreePrime m ∨ ∃ p : ℕ, ThreePrime p ∧ m=2*p := by
  rw [even_criterion mp,←clean_four]
  constructor
  · rintro ⟨nd,clean⟩
    by_cases odd : m%2=1
    · rcases clean_odd odd clean with one | pr
      · exact Or.inl one
      · exact Or.inr (Or.inr (Or.inl pr))
    · have e : m=2*(m/2) := by omega
      have od : (m/2)%2=1 := by
        by_contra! h
        exact nd ⟨m/4,by omega⟩
      have c : Clean (2*(m/2)) := e ▸ clean
      rcases clean_odd od ((clean_twice _).mp c) with one | pr
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr ⟨_,pr,e⟩))
  · rintro (rfl | rfl | pr | ⟨p,hp,rfl⟩)
    · exact ⟨by decide,clean_one⟩
    · exact ⟨by decide,(clean_twice 1).mpr clean_one⟩
    · exact ⟨by obtain ⟨_,r⟩ := pr; omega,clean_prime pr.1 pr.2⟩
    · exact ⟨by obtain ⟨_,r⟩ := hp; omega,(clean_twice p).mpr (clean_prime hp.1 hp.2)⟩

private def Indecomposable (n : ℕ) : Prop :=
  ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=(4*a+1)*(4*b+1)

private theorem trivial_one_divisor {n d : ℕ} (no : Indecomposable n) (r : n%4=1)
    (dv : d ∣ n) (lt : d < n) (dr : d%4=1) : d=1 := by
  by_contra neq
  obtain ⟨e,eq⟩ := dv
  have er : e%4=1 := by
    rw [eq,Nat.mul_mod,dr,one_mul,Nat.mod_mod] at r
    exact r
  have ne : e≠1 := by rintro rfl; simp at eq; omega
  apply no
  exact ⟨d/4,e/4,by omega,by omega,by rwa [show 4*(d/4)+1=d by omega,
    show 4*(e/4)+1=e by omega]⟩

private theorem prime_product_divisor {p q d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (div : d ∣ p*q) : d=1 ∨ d=p ∨ d=q ∨ d=p*q := by
  by_cases pd : p ∣ d
  · obtain ⟨t,rfl⟩ := pd
    have td : t ∣ q := Nat.dvd_of_mul_dvd_mul_left pp.pos div
    rcases qp.eq_one_or_self_of_dvd t td with rfl | rfl
    · exact Or.inr (Or.inl (mul_one _))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have dq : d ∣ q := (pp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left div
    rcases qp.eq_one_or_self_of_dvd d dq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

private theorem indecomposable_iff {n : ℕ} (np : 1 < n) (r : n%4=1) :
    Indecomposable n ↔ n.Prime ∨ ∃ p q : ℕ, ThreePrime p ∧ ThreePrime q ∧ n=p*q := by
  constructor
  · intro no
    by_cases prime : n.Prime
    · exact Or.inl prime
    obtain ⟨u,v,ul,vl,e⟩ := (Nat.not_prime_iff_exists_mul_eq np).mp prime
    have up : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
    have vp : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
    have ou : (u*v)%2=1 := by rw [e]; omega
    obtain ⟨uo,vo⟩ := odd_factor ou
    have clean (d : ℕ) (dp : 0 < d) (dv : d ∣ n) (lt : d < n) : Clean d :=
      fun s hs => trivial_one_divisor no r (hs.trans dv) ((Nat.le_of_dvd dp hs).trans_lt lt)
    have ud : u ∣ n := ⟨v,e.symm⟩
    have vd : v ∣ n := ⟨u,by rw [←e,mul_comm]⟩
    rcases clean_odd uo (clean u up ud ul) with one | hp
    · subst u; simp at e; omega
    rcases clean_odd vo (clean v vp vd vl) with one | hq
    · subst v; simp at e; omega
    exact Or.inr ⟨u,v,hp,hq,e.symm⟩
  · rintro (prime | ⟨p,q,hp,hq,eq⟩) ⟨a,b,ap,bp,e⟩
    · have dv : 4*a+1 ∣ n := ⟨_,e⟩
      rcases prime.eq_one_or_self_of_dvd _ dv with h | h
      · omega
      · have lt : 4*a+1 < (4*a+1)*(4*b+1) := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < 4*b+1 by omega) (by omega : 0 < 4*a+1)
        omega
    · have dv : 4*a+1 ∣ p*q := ⟨4*b+1,eq.symm.trans e⟩
      rcases prime_product_divisor hp.1 hq.1 dv with h | h | h | h
      · omega
      · have := hp.2; omega
      · have := hq.2; omega
      · have lt : 4*a+1 < (4*a+1)*(4*b+1) := by
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < 4*b+1 by omega) (by omega : 0 < 4*a+1)
        omega

/-- For an odd entry x of A327261, 2x−1 is an ordinary prime or a product
of two primes congruent to 3 modulo 4. This is the Hilbert prime criterion. -/
theorem odd_four {k : ℕ} (kp : 0 < k) : Row 4 (2*k+1) ↔
    (4*k+1).Prime ∨ ∃ p q : ℕ, ThreePrime p ∧ ThreePrime q ∧ 4*k+1=p*q := by
  exact (odd_criterion (i:=4) (by decide) kp).trans
    (indecomposable_iff (n:=4*k+1) (by omega) (by omega))

/-- All pairs of consecutive even integers in row four, apart from the
pairs starting at 2 and 4. -/
theorem pair_four {m : ℕ} (hm : 2 < m) :
    Row 4 (2*m) ∧ Row 4 (2*(m+1)) ↔
      ∃ p : ℕ, ThreePrime p ∧ (2*p+1).Prime ∧ m=2*p := by
  constructor
  · rintro ⟨first,next⟩
    rcases (even_four (by omega)).mp first with one | two | prime | ⟨p,hp,eq⟩
    · omega
    · omega
    · have nd := ((even_criterion (by omega)).mp next).1
      have := prime.2
      exact False.elim (nd ⟨(m+1)/4,by omega⟩)
    · rcases (even_four (by omega)).mp next with one | two | prime | ⟨q,_,bad⟩
      · omega
      · omega
      · exact ⟨p,hp,by simpa only [eq] using prime.1,eq⟩
      · omega
  · rintro ⟨p,hp,prime,eq⟩
    refine ⟨(even_four (by omega)).mpr (Or.inr (Or.inr (Or.inr ⟨p,hp,eq⟩))),?_⟩
    apply (even_four (by omega)).mpr
    apply Or.inr; apply Or.inr; apply Or.inl
    exact ⟨by rwa [eq],by have := hp.2; omega⟩

theorem no_three_even {m : ℕ} (hm : 2 < m) :
    ¬ (Row 4 (2*m) ∧ Row 4 (2*(m+1)) ∧ Row 4 (2*(m+2))) := by
  rintro ⟨a,b,c⟩
  obtain ⟨p,_,_,eq⟩ := (pair_four hm).mp ⟨a,b⟩
  obtain ⟨q,_,_,eq'⟩ := (pair_four (m:=m+1) (by omega)).mp ⟨b,c⟩
  omega

/-- The row-four infinitude question for pairs is exactly infinitude of
Sophie Germain primes congruent to 3 modulo 4. -/
theorem infinitely_many_pairs_iff :
    (∀ B : ℕ, ∃ m > B, Row 4 (2*m) ∧ Row 4 (2*(m+1))) ↔
    (∀ B : ℕ, ∃ p > B, ThreePrime p ∧ (2*p+1).Prime) := by
  constructor
  · intro rows B
    obtain ⟨m,lb,h⟩ := rows (2*B+2)
    obtain ⟨p,hp,prime,eq⟩ := (pair_four (by omega)).mp h
    exact ⟨p,by omega,hp,prime⟩
  · intro primes B
    obtain ⟨p,lb,hp,prime⟩ := primes (B+2)
    exact ⟨2*p,by omega,(pair_four (by omega)).mpr ⟨p,hp,prime,rfl⟩⟩

/-- There are unconditionally infinitely many even entries with neither
adjacent even integer in the row. The entries here are 4p with p ≡ 7 mod 12. -/
theorem infinitely_many_isolated_even (B : ℕ) : ∃ x > B,
    Even x ∧ Row 4 x ∧ ¬Row 4 (x-2) ∧ ¬Row 4 (x+2) := by
  obtain ⟨p,lb,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq (B+7) (q:=12) (a:=7)
    (by decide) (by decide)
  change p%12=7 at hr
  have pr : ThreePrime p := ⟨hp,by omega⟩
  have member : Row 4 (2*(2*p)) :=
    (even_four (by omega)).mpr (Or.inr (Or.inr (Or.inr ⟨p,pr,rfl⟩)))
  refine ⟨2*(2*p),by omega,⟨2*p,by omega⟩,member,?_,?_⟩
  · intro h
    have left : Row 4 (2*(2*p-1)) := by rwa [show 2*(2*p-1)=2*(2*p)-2 by omega]
    have middle : Row 4 (2*(2*p-1+1)) := by rwa [show 2*p-1+1=2*p by omega]
    obtain ⟨q,_,_,eq⟩ := (pair_four (by omega)).mp ⟨left,middle⟩
    omega
  · intro h
    have next : Row 4 (2*(2*p+1)) := by rwa [show 2*(2*p+1)=2*(2*p)+2 by omega]
    obtain ⟨q,_,prime,eq⟩ := (pair_four (by omega)).mp ⟨member,next⟩
    have dv : 3 ∣ 2*q+1 := ⟨(2*q+1)/3,by omega⟩
    rcases prime.eq_one_or_self_of_dvd 3 dv with e | e <;> omega

/-- On arguments congruent to 1 modulo 4, this is primality in the
multiplicative monoid of positive integers congruent to 1 modulo 4. -/
def HilbertCandidate (u : ℕ) : Prop :=
  u.Prime ∨ ∃ a b : ℕ, ThreePrime a ∧ ThreePrime b ∧ u=a*b

private theorem odd_value {x : ℕ} (xp : 1 < x) (xo : x%2=1) :
    Row 4 x ↔ HilbertCandidate (2*x-1) := by
  let k := x/2
  have e : x=2*k+1 := by dsimp only [k]; omega
  have t : 2*x-1=4*k+1 := by omega
  rw [t]
  nth_rw 1 [e]
  exact odd_four (by omega)

/-- The five-term runs in A327261 specify OEIS A345357. The exceptional
center 5 is outside this statement. -/
theorem five_run_criterion {m : ℕ} (large : 5 < m) :
    (Row 4 (m-2) ∧ Row 4 (m-1) ∧ Row 4 m ∧ Row 4 (m+1) ∧ Row 4 (m+2)) ↔
    ∃ p : ℕ, m=4*p+1 ∧ ThreePrime p ∧ (2*p+1).Prime ∧
      HilbertCandidate (8*p-3) ∧ HilbertCandidate (8*p+1) ∧ HilbertCandidate (8*p+5) := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    have odd : m%2=1 := by
      by_contra! fail
      let u := (m-2)/2
      have eq : m=2*u+2 := by dsimp only [u]; omega
      have ularge : 2 < u := by
        by_contra! small
        have atEight : Row 4 (2*4) := by rwa [show 2*4=m+2 by omega]
        exact ((even_criterion (by decide)).mp atEight).1 (by decide)
      exact (no_three_even (m:=u) (by omega)) ⟨by rwa [show 2*u=m-2 by omega],
        by rwa [show 2*(u+1)=m by omega],by rwa [show 2*(u+2)=m+2 by omega]⟩
    let u := (m-1)/2
    have eq : m=2*u+1 := by dsimp only [u]; omega
    have hpair := (pair_four (m:=u) (by omega)).mp ⟨by rwa [show 2*u=m-1 by omega],
      by rwa [show 2*(u+1)=m+1 by omega]⟩
    obtain ⟨p,hp,prime,atp⟩ := hpair
    refine ⟨p,by omega,hp,prime,?_,?_,?_⟩
    · have h := (odd_value (x:=m-2) (by omega) (by omega)).mp a
      rwa [show 2*(m-2)-1=8*p-3 by omega] at h
    · have h := (odd_value (by omega) odd).mp c
      rwa [show 2*m-1=8*p+1 by omega] at h
    · have h := (odd_value (x:=m+2) (by omega) (by omega)).mp e
      rwa [show 2*(m+2)-1=8*p+5 by omega] at h
  · rintro ⟨p,eq,hp,prime,a,c,e⟩
    have hpair := (pair_four (m:=2*p) (by omega)).mpr ⟨p,hp,prime,rfl⟩
    refine ⟨(odd_value (by omega) (by omega)).mpr ?_,?_,(odd_value (by omega) (by omega)).mpr ?_,
      ?_,(odd_value (by omega) (by omega)).mpr ?_⟩
    · rwa [show 2*(m-2)-1=8*p-3 by omega]
    · rw [show m-1=2*(2*p) by omega]; exact hpair.1
    · rwa [show 2*m-1=8*p+1 by omega]
    · rw [show m+1=2*(2*p+1) by omega]; exact hpair.2
    · rwa [show 2*(m+2)-1=8*p+5 by omega]

/-- The initial five-term run has center 5, the first entry of A345357. -/
theorem first_five_run :
    Row 4 3 ∧ Row 4 4 ∧ Row 4 5 ∧ Row 4 6 ∧ Row 4 7 := by
  refine ⟨(odd_four (k:=1) (by decide)).mpr (Or.inl (by decide)),
    (even_four (m:=2) (by decide)).mpr (Or.inr (Or.inl rfl)),
    (odd_four (k:=2) (by decide)).mpr (Or.inr ⟨3,3,⟨by decide, rfl⟩,⟨by decide, rfl⟩,rfl⟩),
    (even_four (m:=3) (by decide)).mpr (Or.inr (Or.inr (Or.inl ⟨by decide,rfl⟩))),
    (odd_four (k:=3) (by decide)).mpr (Or.inl (by decide))⟩

private theorem five_dvd_candidate {n : ℕ} (h : HilbertCandidate n) (hd : 5 ∣ n) : n=5 := by
  rcases h with prime | ⟨a,b,ha,hb,rfl⟩
  · rcases prime.eq_one_or_self_of_dvd 5 hd with e | e <;> omega
  · have notFive {p : ℕ} (hp : ThreePrime p) : ¬5 ∣ p := by
      intro dv
      have rem := hp.2
      rcases hp.1.eq_one_or_self_of_dvd 5 dv with e | e <;> omega
    exact False.elim (((Nat.prime_five.dvd_mul).mp hd).elim (notFive ha) (notFive hb))

/-- Every entry of A345357 beyond 5 is 237 modulo 240. -/
theorem five_run_mod_240 {m : ℕ} (large : 5 < m)
    (run : Row 4 (m-2) ∧ Row 4 (m-1) ∧ Row 4 m ∧ Row 4 (m+1) ∧ Row 4 (m+2)) :
    m % 240 = 237 := by
  obtain ⟨p,eq,hp,prime,left,center,_⟩ := (five_run_criterion large).mp run
  have h4 := hp.2
  have l5 : 5 ∣ 8*p-3 → 8*p-3=5 := five_dvd_candidate left
  have c5 : 5 ∣ 8*p+1 → 8*p+1=5 := five_dvd_candidate center
  have p5 : 5 ∣ p → p=5 := by
    intro dv
    rcases hp.1.eq_one_or_self_of_dvd 5 dv with e | e <;> omega
  have q5 : 5 ∣ 2*p+1 → 2*p+1=5 := by
    intro dv
    rcases prime.eq_one_or_self_of_dvd 5 dv with e | e <;> omega
  have r5 : p%5=4 := by
    have h0 : p%5≠0 := by intro z; have := p5 (Nat.dvd_of_mod_eq_zero z); omega
    have h1 : p%5≠1 := by intro z; have := l5 ⟨(8*p-3)/5,by omega⟩; omega
    have h2 : p%5≠2 := by intro z; have := q5 ⟨(2*p+1)/5,by omega⟩; omega
    have h3 : p%5≠3 := by intro z; have := c5 ⟨(8*p+1)/5,by omega⟩; omega
    omega
  have r3 : p%3=2 := by
    have h0 : p%3≠0 := by
      intro z
      rcases hp.1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero z) with e | e <;> omega
    have h1 : p%3≠1 := by
      intro z
      rcases prime.eq_one_or_self_of_dvd 3 ⟨(2*p+1)/3,by omega⟩ with e | e <;> omega
    omega
  omega

end LovlerRows
