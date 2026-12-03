import Mathlib

/-!
# Finite sieves and an explicit proper-power bound for OEIS A401045

The even root k=2t requires simultaneous primality of 2t²-3 and 2t²+3.
For every odd squarefree modulus we count the surviving classes exactly.
For prime moduli ≥5, the count depends only on the prime modulo 24.
On the nonexceptional parameter family k=10u, the two forms are nonsquares
modulo 5. Counting simultaneous prime powers on B≤u≤B³ overcounts
simultaneous primes by at most 24B². Only a lower estimate for those
simultaneous prime powers is needed for the resulting infinitude criterion.

Source https://oeis.org/A401045
Credit: @i-qedaudit
-/
namespace SquarePrimePair

/-- Counts residue classes k for which both k²-6 and k²+6 are units.
For odd moduli these are the local conditions on the even root k. -/
noncomputable def survivors (m : ℕ) : ℕ :=
  Nat.card {x : ZMod m // IsUnit (x ^ 4 - 36)}

theorem survivors_mul {m n : ℕ} (h : m.Coprime n) :
    survivors (m*n) = survivors m * survivors n := by
  let e := ZMod.chineseRemainder h
  let f : {x : ZMod (m*n) // IsUnit (x^4-36)} ≃
      {x : ZMod m // IsUnit (x^4-36)} × {x : ZMod n // IsUnit (x^4-36)} :=
    (e.toEquiv.subtypeEquiv (fun x ↦ by
      rw [← isUnit_map_iff e (x^4-36), map_sub, map_pow, map_ofNat, Prod.isUnit_iff]
      rfl)).trans Equiv.subtypeProdEquivProd
  exact (Nat.card_congr f).trans (Nat.card_prod _ _)

theorem survivors_one : survivors 1 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨inferInstance, ⟨(0 : ZMod 1), by
    rw [Subsingleton.elim ((0 : ZMod 1)^4-36) 1]
    exact isUnit_one⟩⟩

theorem survivors_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    survivors (∏ p ∈ s, p) = ∏ p ∈ s, survivors p := by
  induction s using Finset.induction_on with
  | empty => simpa using survivors_one
  | @insert p s hps ih =>
    have hp := hs p (by simp)
    have hr : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (by simp [hq])
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (hp.coprime_iff_not_dvd).mpr (fun h ↦ hps (by
        have := (Nat.prime_dvd_prime_iff_eq hp (hr q hq)).mp h
        simpa [this] using hq))
    simp [Finset.prod_insert hps, survivors_mul hc, ih hr]

theorem survivors_prime_formula {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (survivors p : ℤ) = p - 2 - legendreSym p 6 - legendreSym p (-6) := by
  classical
  have hp : p.Prime := Fact.out
  let P := fun x : ZMod p ↦ x^2 = 6
  let Q := fun x : ZMod p ↦ x^2 = -6
  have h12 : (12 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 12 := (ZMod.natCast_eq_zero_iff 12 p).mp h
    have h23 := hp.dvd_mul.mp (show p ∣ 4*3 from hd)
    rcases h23 with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 4) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
  have hd : Disjoint P Q := by
    rw [Pi.disjoint_iff]
    intro x
    rw [disjoint_iff_inf_le]
    show ¬(P x ∧ Q x)
    rintro ⟨a,b⟩
    have hx : (6 : ZMod p) = -6 := (show x^2 = 6 from a).symm.trans b
    exact h12 (by linear_combination hx)
  have htest (x : ZMod p) : IsUnit (x^4-36) ↔ ¬(P x ∨ Q x) := by
    rw [isUnit_iff_ne_zero, show x^4-36 = (x^2-6)*(x^2+6) by ring, ne_eq, mul_eq_zero]
    simp [P,Q,sub_eq_zero,add_eq_zero_iff_eq_neg]
  have T := Nat.card_congr (Equiv.subtypeEquivRight htest)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_or_disjoint P Q hd, ZMod.card] at T
  have U := Fintype.card_subtype_le (fun x : ZMod p ↦ P x ∨ Q x)
  rw [Fintype.card_subtype_or_disjoint P Q hd, ZMod.card] at U
  have a := legendreSym.card_sqrts (p := p) (by omega) 6
  have b := legendreSym.card_sqrts (p := p) (by omega) (-6)
  simp only [Set.toFinset_card, Int.cast_ofNat, Int.cast_neg] at a b
  change (Fintype.card {x // P x} : ℤ) = _ at a
  change (Fintype.card {x // Q x} : ℤ) = _ at b
  unfold survivors
  rw [Nat.card_eq_fintype_card]
  omega

/-- Odd primes cut out zero, two or four classes according to their class modulo 24. -/
theorem survivors_prime_table {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    survivors p = if p % 24 = 1 ∨ p % 24 = 5 then p - 4
      else if p % 24 = 13 ∨ p % 24 = 17 then p else p - 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr h2
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have f := survivors_prime_formula (p := p) h5
  rw [legendreSym.at_neg h2] at f
  by_cases h4 : p % 4 = 3
  · rw [ZMod.χ₄_nat_three_mod_four h4] at f
    have m : ¬(p % 24 = 1 ∨ p % 24 = 5) := by omega
    have n : ¬(p % 24 = 13 ∨ p % 24 = 17) := by omega
    simp only [if_neg m, if_neg n]
    omega
  · have h41 : p % 4 = 1 := by omega
    have hqr := @legendreSym.quadratic_reciprocity_one_mod_four p 3 _ _ h41 (by decide)
    norm_num only [Nat.cast_ofNat] at hqr
    have hval : legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
      rw [legendreSym.mod 3 (p : ℤ), ← Int.natCast_mod p 3]
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> rw [h] <;> norm_num
    rw [ZMod.χ₄_nat_one_mod_four h41, one_mul,
      show (6 : ℤ) = 2*3 by decide, legendreSym.mul, legendreSym.at_two h2,
      ← hqr, hval, ZMod.χ₈_nat_eq_if_mod_eight] at f
    have cases24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 13 ∨ p % 24 = 17 := by omega
    rcases cases24 with h | h | h | h <;>
      simp (disch := omega) [h] at f ⊢ <;> omega

theorem survivors_three : survivors 3 = 2 := by
  have f (x : ZMod 3) : IsUnit (x ^ 4 - 36) ↔ x ≠ 0 := by
    rw [isUnit_iff_ne_zero, show (36 : ZMod 3) = 0 by decide, sub_zero]
    simp
  unfold survivors
  rw [Nat.card_congr (Equiv.subtypeEquivRight f), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, ZMod.card]
  simp

theorem survivors_odd_squarefree_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    0 < survivors (∏ p ∈ s, p) := by
  rw [survivors_primes s (fun p hp ↦ (hs p hp).1)]
  apply Finset.prod_pos
  intro p h
  obtain ⟨hp, h2⟩ := hs p h
  by_cases h3 : p = 3
  · subst p
    simp [survivors_three]
  · have h5 : 5 ≤ p := by
      by_contra! hlt
      interval_cases p <;> norm_num at *
    rw [survivors_prime_table hp h5]
    split_ifs <;> omega


/-- Multiplication by 2 transports the square-root sieve to the pair of
quadratic polynomials whose simultaneous prime values give the roots. -/
theorem survivors_parameters {m : ℕ} (hm : Nat.Coprime 2 m) :
    Nat.card {t : ZMod m // IsUnit (2*t^2-3) ∧ IsUnit (2*t^2+3)} = survivors m := by
  have hunit : IsUnit (2 : ZMod m) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 m).mpr hm
  let e := hunit.unit.mulLeft
  apply Nat.card_congr (e.subtypeEquiv ?_)
  intro t
  change (IsUnit (2*t^2-3) ∧ IsUnit (2*t^2+3)) ↔ IsUnit ((↑hunit.unit * t)^4-36)
  rw [hunit.unit_spec, show (2*t)^4-36 = 2^2*((2*t^2-3)*(2*t^2+3)) by ring,
    IsUnit.mul_iff, IsUnit.mul_iff, and_iff_right (hunit.pow 2)]

/-- The two original quadratics are odd for every parameter. -/
theorem two_never_obstructs (t : ZMod 2) :
    IsUnit (2*t^2-3) ∧ IsUnit (2*t^2+3) := by
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, show (2 : ZMod 2) = 0 by decide,
    zero_mul, zero_sub, zero_add]
  decide


/-- The complete parametrization, including the exceptional root 4. The
congruence modulo 5 is the observation recorded in the OEIS entry. -/
theorem root_iff {k p : ℕ} (hp : p.Prime) (hq : (p+6).Prime) :
    k^2 = p+(p+6) ↔ (k=4 ∧ p=5) ∨ ∃ u : ℕ, 0<u ∧ k=10*u ∧ p=50*u^2-3 := by
  constructor
  · intro he
    by_cases h5 : p=5
    · subst p
      left
      exact ⟨(Nat.pow_left_injective (by decide : 2 ≠ 0)) (show k^2=4^2 from he), rfl⟩
    · have hn (q : ℕ) (hq : q.Prime) (hh : q≠5) : (q : ZMod 5) ≠ 0 := by
        intro h
        exact hh ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
          ((ZMod.natCast_eq_zero_iff q 5).mp h)).symm
      have hp5 := hn p hp h5
      have hq5 := hn (p+6) hq (by omega)
      push_cast at hq5
      have mod5 : ∀ a b : ZMod 5, a^2=b+(b+6) → b≠0 → b+6≠0 → a=0 := by decide
      have mod2 : ∀ a b : ZMod 2, a^2=b+(b+6) → a=0 := by decide
      have d5 := (ZMod.natCast_eq_zero_iff k 5).mp (mod5 k p (by simpa using congrArg (fun z : ℕ ↦ (z : ZMod 5)) he) hp5 hq5)
      have d2 := (ZMod.natCast_eq_zero_iff k 2).mp (mod2 k p (by simpa using congrArg (fun z : ℕ ↦ (z : ZMod 2)) he))
      obtain ⟨u,hu⟩ : 10 ∣ k := by omega
      right
      refine ⟨u, ?_, hu, ?_⟩
      · by_contra! hn
        have := hp.two_le
        simp [show u=0 by omega] at hu
        simp [hu] at he
      · rw [hu, show (10*u)^2 = 2*(50*u^2) by ring] at he
        omega
  · rintro (⟨rfl,rfl⟩ | ⟨u, hpos, rfl, rfl⟩)
    · decide
    · have h := Nat.one_le_pow 2 u hpos
      rw [show (10*u)^2 = 2*(50*u^2) by ring]
      omega


open Finset

/-- All odd prime powers of exponent at least 3 below K³ lie in the
image of [1,K] × {0,1,2}. For e=3j+3+r encode p^e by (2^j p,r).
The odd part of the first coordinate recovers the base. -/
theorem higher_powers_bound (s : Finset ℕ) (g : ℕ → ℕ) (K : ℕ)
    (hi : Set.InjOn g s) (hK : ∀ n ∈ s, g n ≤ K^3)
    (hodd : ∀ n ∈ s, ¬2 ∣ g n) (hsq : ∀ n ∈ s, ∀ b, g n ≠ b^2) :
    (s.filter fun n ↦ IsPrimePow (g n) ∧ ¬(g n).Prime).card ≤ K*3 := by
  classical
  let box := Icc 1 K ×ˢ range 3
  let decode (a : ℕ × ℕ) :=
    let j := padicValNat 2 a.1
    (a.1 / 2^j)^(3*j+3+a.2)
  calc
    _ ≤ (box.image decode).card := by
      apply card_le_card_of_injOn g
      · intro n hn
        obtain ⟨hn, hpow, hnot⟩ := mem_filter.mp hn
        obtain ⟨p, e, hp, hepos, he⟩ := (isPrimePow_nat_iff _).mp hpow
        have he3 : 3 ≤ e := by
          by_contra! hl
          rcases (show e = 1 ∨ e = 2 by omega) with rfl | rfl
          · have he1 : p = g n := by simpa using he
            exact hnot (he1 ▸ hp)
          · exact hsq n hn p he.symm
        have hpo : ¬2 ∣ p := fun d ↦ hodd n hn (he ▸ d.trans (dvd_pow_self p (by omega : e≠0)))
        let j := e/3-1
        have er : 3*j+3+e%3=e := by dsimp [j]; omega
        have hsize : 2^j*p ≤ K := by
          apply (Nat.pow_le_pow_iff_left (n:=3) (by decide)).mp
          calc
            _ ≤ (p^j*p)^3 := Nat.pow_le_pow_left
              (Nat.mul_le_mul_right p (Nat.pow_le_pow_left hp.two_le j)) 3
            _ = p^((j+1)*3) := by rw [← pow_succ, ← pow_mul]
            _ ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
            _ ≤ K^3 := he ▸ hK n hn
        have hval : padicValNat 2 (2^j*p)=j := by
          rw [padicValNat.mul (by positivity) hp.ne_zero, padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd hpo, add_zero]
        apply mem_image.mpr
        refine ⟨(2^j*p,e%3), mem_product.mpr ⟨mem_Icc.mpr ⟨?_,hsize⟩,
          mem_range.mpr (Nat.mod_lt _ (by decide))⟩, ?_⟩
        · exact Nat.mul_pos (Nat.two_pow_pos j) hp.pos
        · change (2^j*p / 2^(padicValNat 2 (2^j*p)))^(3*padicValNat 2 (2^j*p)+3+e%3) = g n
          rwa [hval, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), er]
      · exact hi.mono (by intro n hn; exact (mem_filter.mp hn).1)
    _ ≤ box.card := card_image_le
    _ = _ := by simp [box, Nat.card_Icc]

theorem lower_add_three {u : ℕ} (hu : 0 < u) :
    (50*u^2-3)+3 = 50*u^2 := by
  have := Nat.one_le_pow 2 u hu
  omega

theorem forms_mod_five {u : ℕ} (hu : 0 < u) :
    (50*u^2-3)%5 = 2 ∧ (50*u^2+3)%5 = 3 := by
  have h := congrArg (· % 5) (lower_add_three hu)
  have hm : 50*u^2 % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide) _)
  rw [Nat.add_mod, hm] at h
  constructor
  · omega
  · rw [Nat.add_mod, hm]

theorem square_mod_five (b : ℕ) : b^2%5 ≠ 2 ∧ b^2%5 ≠ 3 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt b (by decide : 0 < 5)
  interval_cases h : b%5 <;> decide

/-- On the natural parameter range [B,B³], with k=10u, at most this many
prime-power pairs contain a composite. -/
theorem exceptional_pairs_bound {B : ℕ} (hB : 0 < B) :
    ((Icc B (B^3)).filter fun u ↦
      (IsPrimePow (50*u^2-3) ∧ ¬(50*u^2-3).Prime) ∨
      (IsPrimePow (50*u^2+3) ∧ ¬(50*u^2+3).Prime)).card ≤
      24*B^2 := by
  classical
  let s := Icc B (B^3)
  let L := 50*B^6+3
  let K := 4*B^2
  have pos (u) (h : u ∈ s) : 0 < u := hB.trans_le (mem_Icc.mp h).1
  have lim (u) (h : u ∈ s) : 50*u^2+3 ≤ L := by
    have hsq := Nat.pow_le_pow_left (mem_Icc.mp h).2 2
    simpa [L, ← pow_mul] using Nat.add_le_add_right (Nat.mul_le_mul_left 50 hsq) 3
  have cube : L ≤ K^3 := by
    dsimp [L,K]
    have := Nat.one_le_pow 6 B hB
    nlinarith only [this]
  have injp : Set.InjOn (fun u : ℕ ↦ 50*u^2+3) s := by
    intro u _ v _ h
    apply (Nat.pow_left_injective (by decide : 2 ≠ 0))
    change 50*u^2+3 = 50*v^2+3 at h
    change u^2 = v^2
    omega
  have injm : Set.InjOn (fun u : ℕ ↦ 50*u^2-3) s := by
    intro u hu v hv h
    apply injp hu hv
    change 50*u^2-3 = 50*v^2-3 at h
    change 50*u^2+3 = 50*v^2+3
    have := lower_add_three (pos u hu)
    have := lower_add_three (pos v hv)
    omega
  have hm := higher_powers_bound s (fun u ↦ 50*u^2-3) K injm
    (fun u h ↦ (Nat.sub_le _ _).trans (by have := (lim u h).trans cube; omega))
    (by intro u h; have := lower_add_three (pos u h); omega) (by
      intro u hu b he
      exact (square_mod_five b).1 ((congrArg (· % 5) he.symm).trans (forms_mod_five (pos u hu)).1))
  have hp := higher_powers_bound s (fun u ↦ 50*u^2+3) K injp
    (fun u h ↦ (lim u h).trans cube) (by intro u _; omega) (by
      intro u hu b he
      exact (square_mod_five b).2 ((congrArg (· % 5) he.symm).trans (forms_mod_five (pos u hu)).2))
  rw [Finset.filter_or]
  have hun := Finset.card_union_le
    (s.filter fun u ↦ IsPrimePow (50*u^2-3) ∧ ¬(50*u^2-3).Prime)
    (s.filter fun u ↦ IsPrimePow (50*u^2+3) ∧ ¬(50*u^2+3).Prime)
  dsimp [K] at hm hp
  calc
    _ ≤ _ := hun
    _ ≤ _ := by nlinarith only [hm,hp]

/-- Counting prime powers in both forms overcounts simultaneous primes by
at most 24B², uniformly for every positive scale B. -/
theorem count_discrepancy {B : ℕ} (hB : 0 < B) :
    let s := Icc B (B^3)
    let primeCount := (s.filter fun u ↦ (50*u^2-3).Prime ∧ (50*u^2+3).Prime).card
    let powerCount := (s.filter fun u ↦ IsPrimePow (50*u^2-3) ∧ IsPrimePow (50*u^2+3)).card
    primeCount ≤ powerCount ∧ powerCount ≤ primeCount + 24*B^2 := by
  classical
  let s := Icc B (B^3)
  let good := s.filter fun u ↦ (50*u^2-3).Prime ∧ (50*u^2+3).Prime
  let powers := s.filter fun u ↦ IsPrimePow (50*u^2-3) ∧ IsPrimePow (50*u^2+3)
  let bad := s.filter fun u ↦
    (IsPrimePow (50*u^2-3) ∧ ¬(50*u^2-3).Prime) ∨
    (IsPrimePow (50*u^2+3) ∧ ¬(50*u^2+3).Prime)
  change good.card ≤ powers.card ∧ powers.card ≤ good.card + 24*B^2
  constructor
  · apply card_le_card
    intro u hu
    obtain ⟨hs,hm,hp⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hs,hm.isPrimePow,hp.isPrimePow⟩
  · have cover : powers ⊆ good ∪ bad := by
      intro u hu
      obtain ⟨hs,hm,hp⟩ := mem_filter.mp hu
      by_cases h : (50*u^2-3).Prime ∧ (50*u^2+3).Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
      · apply mem_union_right
        apply mem_filter.mpr
        exact ⟨hs, by
          by_cases hl : (50*u^2-3).Prime
          · exact Or.inr ⟨hp,fun hr ↦ h ⟨hl,hr⟩⟩
          · exact Or.inl ⟨hm,hl⟩⟩
    exact (card_le_card cover).trans ((card_union_le good bad).trans
      (Nat.add_le_add_left (exceptional_pairs_bound hB) _))


end SquarePrimePair
