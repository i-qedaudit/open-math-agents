import LovlerRows

/-!
# Consecutive entries in Lovler's array

Dickson's prime-tuples conjecture for positive-slope affine forms implies
the maximal runs predicted in OEIS A327263. The proof constructs an
admissible family with values congruent to 1 or -1 at a common input.
All uses of the prime-tuples conjecture are explicit hypotheses.
-/

namespace LovlerRows
open OMA.S_oeis_a327263

/-- The natural-number form of Dickson's conjecture, with nonnegative
constant terms and the usual absence of a fixed prime divisor. -/
def DicksonConjecture : Prop :=
  ∀ S : Finset (ℕ × ℕ), (∀ f ∈ S, 0 < f.1) →
    (∀ p : ℕ, p.Prime → ∃ u : ℕ, ∀ f ∈ S, ¬ p ∣ f.1*u+f.2) →
    ∀ B : ℕ, ∃ t > B, ∀ f ∈ S, (f.1*t+f.2).Prime

private theorem signed_primes (conj : DicksonConjecture) (A B : ℕ) :
    ∃ t > B, ∀ a : ℕ, 0 < a → a ≤ A → (a*t-1).Prime ∧ (a*t+1).Prime := by
  classical
  let I := Finset.Icc 1 A
  let neg (a : ℕ) : ℕ × ℕ := (a,a-1)
  let pos (a : ℕ) : ℕ × ℕ := (a,a+1)
  let S := I.image neg ∪ I.image pos
  have slope (f : ℕ × ℕ) (h : f ∈ S) : 0 < f.1 := by
    rcases Finset.mem_union.mp h with h | h <;> obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h <;>
      exact (Finset.mem_Icc.mp ha).1
  have admissible (p : ℕ) (hp : p.Prime) : ∃ u : ℕ, ∀ f ∈ S, ¬ p ∣ f.1*u+f.2 := by
    refine ⟨p-1,?_⟩
    intro f hf
    have ident (a : ℕ) : a*(p-1)+a=a*p := by
      rw [←Nat.mul_succ,show (p-1).succ=p by have := hp.pos; omega]
    rcases Finset.mem_union.mp hf with h | h <;> obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    · change ¬p ∣ a*(p-1)+(a-1)
      have ap : 0 < a := (Finset.mem_Icc.mp ha).1
      intro dv
      have diff := Nat.dvd_sub (Nat.dvd_mul_left p a) dv
      rw [←ident] at diff
      exact hp.not_dvd_one (by rwa [show a*(p-1)+a-(a*(p-1)+(a-1))=1 by omega] at diff)
    · change ¬p ∣ a*(p-1)+(a+1)
      rw [←Nat.add_assoc,ident]
      intro dv
      exact hp.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_mul_left p a)).mp dv)
  obtain ⟨t,lt,many⟩ := conj S slope admissible B
  refine ⟨t+1,by omega,?_⟩
  intro a ap aA
  have mem : a ∈ I := Finset.mem_Icc.mpr ⟨ap,aA⟩
  have negPrime := many (neg a) (Finset.mem_union_left _ (Finset.mem_image_of_mem neg mem))
  have posPrime := many (pos a) (Finset.mem_union_right _ (Finset.mem_image_of_mem pos mem))
  change (a*t+(a-1)).Prime at negPrime
  change (a*t+(a+1)).Prime at posPrime
  rw [Nat.mul_succ]
  exact ⟨by rwa [show a*t+a-1=a*t+(a-1) by omega],by rwa [Nat.add_assoc]⟩

private theorem reflected_divisor {i q v a : ℕ} (minus : i ∣ q+1)
    (eq : i*a+1=q*v) : i ∣ v+1 := by
  have h : i ∣ i*a+(v+1) := by
    rw [show i*a+(v+1)=i*a+1+v by omega,eq,show q*v+v=(q+1)*v by ring]
    exact dvd_mul_of_dvd_left minus v
  exact (Nat.dvd_add_right (Nat.dvd_mul_right i a)).mp h

private theorem times_prime_even {i d q : ℕ} (hi : 2 ≤ i) (hd : 0 < d)
    (small : d+1 < i) (pq : q.Prime) (large : i < q) (minus : i ∣ q+1) :
    Row i (2*(d*q)) := by
  have prodPos : 0 < d*q := Nat.mul_pos hd pq.pos
  apply (even_criterion prodPos).mpr
  constructor
  · intro dvd
    have cop : i.Coprime q := (pq.coprime_iff_not_dvd.mpr
      (fun h => large.not_ge (Nat.le_of_dvd (by omega) h))).symm
    have := Nat.le_of_dvd hd (cop.dvd_of_dvd_mul_right dvd)
    omega
  · intro a ha
    rintro ⟨c,eq⟩
    have divides : q ∣ (i*a+1)*c := eq ▸ Nat.dvd_mul_left q d
    rcases pq.dvd_mul.mp divides with first | second
    · obtain ⟨v,vEq⟩ := first
      have dEq : d=v*c := Nat.eq_of_mul_eq_mul_left pq.pos (by
        calc q*d = (i*a+1)*c := by rwa [Nat.mul_comm q d]
             _ = q*(v*c) := by rw [vEq]; ring)
      have vl : v ≤ d := Nat.le_of_dvd hd ⟨c,dEq⟩
      have range := Nat.le_of_dvd (show 0 < v+1 by omega) (reflected_divisor minus vEq)
      omega
    · obtain ⟨v,vEq⟩ := second
      have dEq : d=(i*a+1)*v := Nat.eq_of_mul_eq_mul_left pq.pos (by
        calc q*d = (i*a+1)*c := by rwa [Nat.mul_comm q d]
             _ = q*((i*a+1)*v) := by rw [vEq]; ring)
      have lower := Nat.le_of_dvd hd (show i*a+1 ∣ d from ⟨v,dEq⟩)
      have whole : i ≤ i*a := by simpa only [mul_one] using Nat.mul_le_mul_left i (show 1 ≤ a from ha)
      omega

private theorem no_odd_factorization {i d q : ℕ} (small : d < (i-1)*(i+1))
    (pq : q.Prime) (minus : i ∣ q+1) :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d*q=(i*a+1)*(i*b+1) := by
  rintro ⟨a,b,ha,hb,eq⟩
  have obstruct (x y : ℕ) (yp : 0 < y) (eqn : d*q=(i*x+1)*(i*y+1))
      (div : q ∣ i*x+1) : False := by
    obtain ⟨v,vEq⟩ := div
    have dEq : d=v*(i*y+1) := Nat.eq_of_mul_eq_mul_left pq.pos (by
      calc q*d = (i*x+1)*(i*y+1) := by rwa [Nat.mul_comm q d]
           _ = q*(v*(i*y+1)) := by rw [vEq]; ring)
    have high := Nat.le_of_dvd (show 0 < v+1 by omega) (reflected_divisor minus vEq)
    have lower : i ≤ i*y := by simpa only [mul_one] using Nat.mul_le_mul_left i (show 1 ≤ y from yp)
    have bd := Nat.mul_le_mul (show i-1 ≤ v by omega) (show i+1 ≤ i*y+1 by omega)
    omega
  have dvd : q ∣ (i*a+1)*(i*b+1) := eq ▸ Nat.dvd_mul_left q d
  rcases pq.dvd_mul.mp dvd with L | R
  · exact obstruct a b hb eq L
  · exact obstruct b a ha (eq.trans (Nat.mul_comm _ _)) R

private theorem split_reflected {v Q t d : ℕ} (h : d ∣ Q) :
    d*(v*(Q/d)*t-1) = v*Q*t-d := by
  rw [Nat.mul_sub_left_distrib, mul_one]
  have prod : d*(v*(Q/d)*t) = v*(d*(Q/d))*t := by ring
  rw [prod,Nat.mul_div_cancel' h]

/-- Arbitrarily late, the same K supports i-2 successive even members and
i successive odd members. Here d and r count backwards from the common end. -/
theorem runs_of_dickson (conj : DicksonConjecture) (i : ℕ) (hi : 2 ≤ i) (B : ℕ) :
    ∃ K > B+i, (∀ d : ℕ, 0 < d → d ≤ i-2 → Row i (2*(K-d))) ∧
      (∀ r : ℕ, r < i → Row i (2*(K-r)+1)) := by
  let Q := (i*i).factorial
  have Qpos : 0 < Q := Nat.factorial_pos _
  have ip : 0 < i := by omega
  have ile : i ≤ i*i := by simpa only [mul_one] using Nat.mul_le_mul_left i (show 1 ≤ i by omega)
  obtain ⟨t,ht,primes⟩ := signed_primes conj (i*i*Q) (B+i+2)
  let K := i*Q*t
  have Klt : t ≤ K := by
    have p : 1 ≤ i*Q := Nat.mul_pos ip Qpos
    simpa only [K,one_mul] using Nat.mul_le_mul_right t p
  have witness (v d : ℕ) (vp : 0 < v) (vi : i ∣ v) (vmax : v ≤ i*i)
      (dp : 0 < d) (dQ : d ∣ Q) :
      ∃ q : ℕ, q.Prime ∧ i < q ∧ i ∣ q+1 ∧ v*Q*t-d=d*q := by
    let a := v*(Q/d)
    have ap : 0 < a := Nat.mul_pos vp (Nat.div_pos (Nat.le_of_dvd Qpos dQ) dp)
    have aBound : a ≤ i*i*Q := Nat.mul_le_mul vmax (Nat.div_le_self Q d)
    have atLeast : t ≤ a*t := by
      simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ a from ap)
    have plus : a*t-1+1=a*t := by omega
    refine ⟨a*t-1,(primes a ap aBound).1,by omega,?_,(split_reflected dQ).symm⟩
    rw [plus]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left vi (Q/d)) t
  refine ⟨K,by omega,?_,?_⟩
  · intro d dp dl
    have div : d ∣ Q := Nat.dvd_factorial dp (by omega)
    obtain ⟨q,pq,large,minus,eq⟩ := witness i d ip (dvd_refl i) ile dp div
    change K-d=d*q at eq
    rw [eq]
    exact times_prime_even hi dp (by omega) pq large minus
  · intro r ri
    by_cases zr : r=0
    · subst r
      simp only [Nat.sub_zero]
      apply (odd_criterion ip (by omega)).mpr
      have ab : 0 < i*i*Q := Nat.mul_pos (Nat.mul_pos ip ip) Qpos
      have prime : (i*K+1).Prime := by
        rw [show i*K+1=(i*i*Q)*t+1 by dsimp [K]; ring]
        exact (primes _ ab le_rfl).2
      rintro ⟨a,b,ap,bp,eq⟩
      rw [eq] at prime
      exact Nat.not_prime_mul (by have := Nat.mul_pos ip ap; omega)
        (by have := Nat.mul_pos ip bp; omega) prime
    · let d := i*r-1
      have rp : 0 < r := by omega
      have lower : i ≤ i*r := by simpa only [mul_one] using Nat.mul_le_mul_left i (show 1 ≤ r from rp)
      have deq : d+1=i*r := by dsimp [d]; omega
      have dp : 0 < d := by omega
      have im : i-1+1=i := by omega
      have up := Nat.mul_le_mul_left i (show r ≤ i-1 by omega)
      have small : d < (i-1)*(i+1) := by nlinarith
      have dQ : d ∣ Q := Nat.dvd_factorial dp (by nlinarith)
      obtain ⟨q,pq,_,minus,eq⟩ := witness (i*i) d (Nat.mul_pos ip ip)
        (Nat.dvd_mul_right i i) le_rfl dp dQ
      apply (odd_criterion ip (by omega)).mpr
      have same : i*(K-r)+1=i*i*Q*t-d := by
        have sum : K-r+r=K := by omega
        have mul := congrArg (fun n : ℕ => i*n) sum
        change i*(K-r+r)=i*K at mul
        rw [Nat.mul_add] at mul
        have id : i*K=i*i*Q*t := by dsimp [K]; ring
        omega
      rw [same,eq]
      exact no_odd_factorization small pq minus

/-- Dickson's conjecture implies infinitely many runs of 2i-3 consecutive
integers in row i. At i=4 these are the five-term runs in OEIS A345357. -/
theorem consecutive_of_dickson (conj : DicksonConjecture) (i : ℕ) (hi : 2 ≤ i) (B : ℕ) :
    ∃ s > B, ∀ j < 2*i-3, Row i (s+j) := by
  obtain ⟨K,big,ev,od⟩ := runs_of_dickson conj i hi B
  let s := 2*(K-(i-1))+1
  refine ⟨s,by dsimp [s]; omega,?_⟩
  intro j lj
  by_cases isEven : (s+j)%2=0
  · let d := K-(s+j)/2
    have eq : s+j=2*(K-d) := by dsimp [d,s] at *; omega
    rw [eq]
    exact ev d (by dsimp [d,s]; omega) (by dsimp [d,s]; omega)
  · let r := K-(s+j)/2
    have eq : s+j=2*(K-r)+1 := by dsimp [r,s] at *; omega
    rw [eq]
    exact od r (by dsimp [r,s]; omega)

private theorem missing_even_residues {i m : ℕ} (hm : 1 < m) (r : m%i=0 ∨ m%i=1) :
    ¬Row i (2*m) := by
  intro member
  obtain ⟨nd,forbid⟩ := (even_criterion (by omega)).mp member
  rcases r with z | one
  · exact nd (Nat.dvd_of_mod_eq_zero z)
  · have id := Nat.mod_add_div m i
    rw [one] at id
    have pos : 0 < m/i := by
      by_contra no
      rw [Nat.eq_zero_of_not_pos no,mul_zero] at id
      omega
    exact forbid (m/i) pos (by rw [show i*(m/i)+1=m by omega])

/-- After the initial even entry, no run of i-1 even integers can occur. -/
theorem even_run_upper {i m : ℕ} (hi : 2 ≤ i) (hm : 1 < m) :
    ∃ j < i-1, ¬ Row i (2*(m+j)) := by
  let r := m%i
  have bound : r < i := Nat.mod_lt _ (by omega)
  by_cases low : r ≤ 1
  · exact ⟨0,by omega,by simpa only [add_zero] using
      missing_even_residues hm (show m%i=0 ∨ m%i=1 by dsimp [r] at low; omega)⟩
  · refine ⟨i-r,by omega,missing_even_residues (by omega) (Or.inl ?_)⟩
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨m/i+1,?_⟩
    have id := Nat.mod_add_div m i
    change r+i*(m/i)=m at id
    rw [Nat.mul_add,mul_one]
    omega

/-- After the initial odd run, each block of i+1 odd integers misses an entry. -/
theorem odd_run_upper {i k : ℕ} (hi : 0 < i) (hk : 1 < k) :
    ∃ j < i+1, ¬ Row i (2*(k+j)+1) := by
  let u := (k-2)/(i+1)
  let r := (k-2)%(i+1)
  have rem : r < i+1 := Nat.mod_lt _ (by omega)
  have id := Nat.mod_add_div (k-2) (i+1)
  change r+(i+1)*u=k-2 at id
  refine ⟨i-r,by omega,?_⟩
  intro row
  have none := (odd_criterion hi (by omega)).mp row
  have eq : k+(i-r)=(i+1)*(u+1)+1 := by rw [Nat.mul_add,mul_one]; omega
  apply none
  exact ⟨1,u+1,by decide,Nat.succ_pos u,by rw [eq]; ring⟩

/-- No interval of 2i-2 consecutive integers starting above 2 is contained
in the row. Thus the length in consecutive_of_dickson is sharp. -/
theorem consecutive_run_upper (i : ℕ) (hi : 2 ≤ i) (s : ℕ) (hs : 2 < s) :
    ∃ j < 2*i-2, ¬Row i (s+j) := by
  let m := (s+1)/2
  have hm : 1 < m := by dsimp [m]; omega
  obtain ⟨j,jb,miss⟩ := even_run_upper hi hm
  refine ⟨2*(m+j)-s,by dsimp [m]; omega,?_⟩
  rwa [show s+(2*(m+j)-s)=2*(m+j) by dsimp [m]; omega]

/-- In particular, Dickson's conjecture implies that OEIS A345357 is infinite. -/
theorem infinitely_many_five_runs_of_dickson (conj : DicksonConjecture) (B : ℕ) :
    ∃ m > B, Row 4 (m-2) ∧ Row 4 (m-1) ∧ Row 4 m ∧ Row 4 (m+1) ∧ Row 4 (m+2) := by
  obtain ⟨s,large,all⟩ := consecutive_of_dickson conj 4 (by decide) (B+5)
  refine ⟨s+2,by omega,?_,?_,all 2 (by decide),?_,?_⟩
  · simpa only [Nat.add_sub_cancel,add_zero] using all 0 (by decide)
  · simpa only [show s+2-1=s+1 by omega] using all 1 (by decide)
  · simpa only [show s+2+1=s+3 by omega] using all 3 (by decide)
  · simpa only [show s+2+2=s+4 by omega] using all 4 (by decide)

end LovlerRows
