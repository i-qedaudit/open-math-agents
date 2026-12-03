import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ChineseRemainder

/-! A quasiprime array for invisible lattice configurations in every finite dimension.
Goodrich, Mbirika and Nielsen, arXiv:1805.03186, Question 2.

The cells may have arbitrary nonnegative offsets on each axis. Taking the cells to
be the Cartesian product of the desired offset intervals gives a rectangular box. -/
namespace QuasiprimeArrays

variable {Axis Cell : Type*} [Fintype Axis] [Fintype Cell]

/-- The gcd of the coordinates at one cell. -/
def content (x : Axis → ℕ) (offset : Cell → Axis → ℕ) (c : Cell) : ℕ :=
  Finset.univ.gcd fun a => x a+offset c a

/-- Every cell gcd divides this period. -/
def period (x : Axis → ℕ) (offset : Cell → Axis → ℕ) : ℕ :=
  Finset.univ.lcm (content x offset)

/-- A prime is placed at a cell that realizes its full exponent in the period. -/
def Valid (x : Axis → ℕ) (offset : Cell → Axis → ℕ) (place : ℕ → Cell) : Prop :=
  let m := period x offset
  ∀ p ∈ m.primeFactors, (content x offset (place p)).factorization p = m.factorization p

theorem placement_exists [Nonempty Cell] (x : Axis → ℕ) (offset : Cell → Axis → ℕ)
    (nonzero : ∀ c, content x offset c ≠ 0) : ∃ place, Valid x offset place := by
  classical
  have attains (p : ℕ) : ∃ c, (content x offset c).factorization p = (period x offset).factorization p := by
    rw [period,Finset.factorization_lcm (fun c _ => nonzero c)]
    obtain ⟨c,_,h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c => (content x offset c).factorization p)
    exact ⟨c,h.symm⟩
  choose place prop using attains
  exact ⟨place,fun p _ => prop p⟩

/-- The product of the retained prime powers on the slice at offset i on axis a. -/
def slice (x : Axis → ℕ) (offset : Cell → Axis → ℕ) (place : ℕ → Cell) (a : Axis) (i : ℕ) : ℕ :=
  let m := period x offset
  ∏ p ∈ m.primeFactors.filter (fun p => offset (place p) a = i), p ^ m.factorization p

private theorem product_dvd {m n : ℕ} {s : Finset ℕ} (sub : s ⊆ m.primeFactors) :
    (∏ p ∈ s, p^m.factorization p) ∣ n ↔ ∀ p ∈ s, p^m.factorization p ∣ n := by
  have cop : Set.Pairwise (s : Set ℕ)
      (fun p q => Nat.Coprime (p^m.factorization p) (q^m.factorization q)) := by
    intro p hp q hq ne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (sub hp))
      (Nat.prime_of_mem_primeFactors (sub hq))).mpr ne).pow ..
  rw [← Finset.lcm_eq_prod cop,Finset.lcm_dvd_iff]

private theorem congruences {m u v : ℕ} (hm : m ≠ 0) :
    Nat.ModEq m u v ↔ ∀ p ∈ m.primeFactors, Nat.ModEq (p^m.factorization p) u v := by
  have gap (d : ℕ) : Nat.ModEq d u v ↔ d ∣ ((v:ℤ)-(u:ℤ)).natAbs := by
    rw [Nat.modEq_iff_dvd,← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  simp only [gap]
  calc
    m ∣ ((v:ℤ)-(u:ℤ)).natAbs ↔ (∏ p ∈ m.primeFactors, p^m.factorization p) ∣ _ :=
      iff_of_eq (congrArg (fun d : ℕ => d ∣ ((v:ℤ)-(u:ℤ)).natAbs) (Nat.prod_primeFactors_pow_factorization hm))
    _ ↔ _ := product_dvd (m:=m) (s:=m.primeFactors) (by rfl)

private theorem shift {d x u i : ℕ} (dv : d ∣ x+i) :
    d ∣ u+i ↔ Nat.ModEq d u x :=
  ⟨fun q => Nat.ModEq.add_right_cancel' i (q.modEq_zero_nat.trans dv.zero_modEq_nat),
   fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_right i).trans dv.modEq_zero_nat)⟩

/-- For any choice among tied maximal exponents, the simultaneous solutions of
all slice congruences are exactly the componentwise translates by the period. -/
theorem reconstruct {x : Axis → ℕ} {offset : Cell → Axis → ℕ}
    {place : ℕ → Cell} (nonzero : ∀ c, content x offset c ≠ 0)
    (valid : Valid x offset place) (u : Axis → ℕ) :
    (∀ a i, slice x offset place a i ∣ u a+i) ↔
      ∀ a, Nat.ModEq (period x offset) (u a) (x a) := by
  let m := period x offset
  have nz : m ≠ 0 := fun h => by
    obtain ⟨c,_,hc⟩ := Finset.lcm_eq_zero_iff.mp h
    exact nonzero c hc
  have original (p : ℕ) (hp : p ∈ m.primeFactors) (a : Axis) :
      p^m.factorization p ∣ x a+offset (place p) a := by
    rw [← valid p hp]
    exact (Nat.ordProj_dvd ..).trans (Finset.gcd_dvd (Finset.mem_univ a))
  have row (a : Axis) (i : ℕ) : slice x offset place a i ∣ u a+i ↔
      ∀ p ∈ m.primeFactors, offset (place p) a = i → p^m.factorization p ∣ u a+i := by
    rw [slice,product_dvd (Finset.filter_subset ..)]
    simp only [Finset.mem_filter, and_imp]
    rfl
  constructor
  · intro h a
    apply (congruences nz).mpr
    intro p hp
    exact (shift (original p hp a)).mp ((row a _).mp (h a _) p hp rfl)
  · intro h a i
    apply (row a i).mpr
    rintro p hp rfl
    exact (shift (original p hp a)).mpr ((congruences nz).mp (h a) p hp)

/-- Translating by any solution preserves every original cell divisor. -/
theorem content_dvd_of_translate {x u : Axis → ℕ} {offset : Cell → Axis → ℕ}
    (h : ∀ a, Nat.ModEq (period x offset) (u a) (x a)) (c : Cell) :
    content x offset c ∣ content u offset c := by
  apply Finset.dvd_gcd
  intro a _
  have dv : content x offset c ∣ x a+offset c a := Finset.gcd_dvd (Finset.mem_univ a)
  exact (shift dv).mpr ((h a).of_dvd (Finset.dvd_lcm (Finset.mem_univ c)))

theorem hidden_translates [Nonempty Axis] {x u : Axis → ℕ} {offset : Cell → Axis → ℕ}
    (hidden : ∀ c, 1 < content x offset c) (positive : ∀ a, 0 < u a)
    (h : ∀ a, Nat.ModEq (period x offset) (u a) (x a)) :
    ∀ c, 1 < content u offset c := by
  intro c
  have np : 0 < content u offset c := by
    by_contra! bad
    obtain ⟨a⟩ := ‹Nonempty Axis›
    have z := Finset.gcd_eq_zero_iff.mp (show content u offset c=0 by omega) a (Finset.mem_univ a)
    have := positive a
    omega
  exact (hidden c).trans_le (Nat.le_of_dvd np (content_dvd_of_translate h c))


omit [Fintype Cell] in
/-- At a nonzero lattice point, a gcd exceeding one is equivalent to the existence
of a prime dividing every coordinate. -/
theorem invisible_iff_common_prime (x : Axis → ℕ) (offset : Cell → Axis → ℕ) (c : Cell)
    (positive : ∃ a, 0 < x a+offset c a) :
    1 < content x offset c ↔ ∃ p : ℕ, p.Prime ∧ ∀ a, p ∣ x a+offset c a := by
  constructor
  · intro h
    exact ⟨(content x offset c).minFac,Nat.minFac_prime (by omega),fun a =>
      (Nat.minFac_dvd _).trans (Finset.gcd_dvd (Finset.mem_univ a))⟩
  · rintro ⟨p,pp,all⟩
    have nz : 0 < content x offset c := by
      by_contra! zero
      obtain ⟨a,ha⟩ := positive
      have := Finset.gcd_eq_zero_iff.mp (show content x offset c=0 by omega) a (Finset.mem_univ a)
      omega
    exact pp.one_lt.trans_le (Nat.le_of_dvd nz (Finset.dvd_gcd (fun a _ => all a)))

/-- With some axes fixed, a hidden cube can be completed precisely when the gcd
at every fixed corner has one distinct prime available for each new corner.
The free lower coordinates can all be chosen above any prescribed bound. -/
theorem extension_criterion {Fixed Free : Type*} [Fintype Fixed] [Fintype Free] [Nonempty Fixed]
    (x : Fixed → ℕ) (positive : ∀ a, 0<x a) (bound : ℕ) :
    (∃ y : Free → ℕ, (∀ b, bound < y b) ∧
      ∀ (e : Fixed → Bool) (f : Free → Bool), ∃ p : ℕ, p.Prime ∧
        (∀ a, p ∣ x a+(e a).toNat) ∧ (∀ b, p ∣ y b+(f b).toNat)) ↔
    ∀ e : Fixed → Bool, 2^(Fintype.card Free) ≤
      (content x (fun (v : Fixed → Bool) a => (v a).toNat) e).primeFactors.card := by
  classical
  let g (e : Fixed → Bool) := content x (fun (v : Fixed → Bool) a => (v a).toNat) e
  have nz (e) : g e ≠ 0 := by
    intro zero
    obtain ⟨a⟩ := ‹Nonempty Fixed›
    have h := Finset.gcd_eq_zero_iff.mp zero a (Finset.mem_univ a)
    change x a+(e a).toNat=0 at h
    have := positive a
    omega
  have separate {p n : ℕ} {i j : Bool} (pp : p.Prime)
      (hi : p ∣ n+i.toNat) (hj : p ∣ n+j.toNat) : i=j := by
    have no (a : p ∣ n) (b : p ∣ n+1) : False := pp.not_dvd_one ((Nat.dvd_add_iff_right a).mpr b)
    cases i <;> cases j <;> simp_all
  constructor
  · rintro ⟨y,_,corners⟩ e
    choose w prime fixed free using corners e
    let assign (f : Free → Bool) : (g e).primeFactors :=
      ⟨w f,Nat.mem_primeFactors.mpr ⟨prime f,Finset.dvd_gcd (fun a _ => fixed f a),nz e⟩⟩
    have inj : Function.Injective assign := by
      intro f h eq
      have same : w f = w h := congrArg Subtype.val eq
      funext b
      exact separate (prime f) (free f b) (same ▸ free h b)
    simpa [g] using Fintype.card_le_of_injective assign inj
  · intro room
    have enough (e : Fixed → Bool) : Nonempty ((Free → Bool) ↪ (g e).primeFactors) := by
      apply Function.Embedding.nonempty_iff_card_le.mpr
      simpa [g] using room e
    let assign (e : Fixed → Bool) := Classical.choice (enough e)
    let label (v : (Fixed → Bool) × (Free → Bool)) : ℕ := assign v.1 v.2
    have prime (v) : (label v).Prime :=
      Nat.prime_of_mem_primeFactors (assign v.1 v.2).property
    have onFixed (v) (a) : label v ∣ x a+(v.1 a).toNat :=
      (Nat.dvd_of_mem_primeFactors (assign v.1 v.2).property).trans (Finset.gcd_dvd (Finset.mem_univ a))
    have inject : Function.Injective label := by
      rintro ⟨e,f⟩ ⟨e',f'⟩ same
      have ee : e=e' := funext fun a => separate (prime (e,f)) (onFixed (e,f) a) (same ▸ onFixed (e',f') a)
      subst e'
      exact Prod.ext rfl ((assign e).injective (Subtype.ext same))
    have cop : Set.Pairwise (Finset.univ : Finset ((Fixed → Bool) × (Free → Bool)))
        (fun i j => (label i).Coprime (label j)) :=
      fun i _ j _ ij => (Nat.coprime_primes (prime i) (prime j)).mpr (fun h => ij (inject h))
    let residue (b : Free) (v : (Fixed → Bool) × (Free → Bool)) : ℕ :=
      if v.2 b then label v-1 else 0
    let crt (b : Free) := Nat.chineseRemainderOfFinset (residue b) label Finset.univ
      (fun v _ => (prime v).ne_zero) cop
    let m := ∏ v, label v
    have mp : 0<m := Finset.prod_pos (fun v _ => (prime v).pos)
    refine ⟨fun b => (crt b).val+(bound+1)*m,fun b => ?_,?_⟩
    · change bound < (crt b).val+(bound+1)*m
      have le := Nat.le_mul_of_pos_right (bound+1) mp
      omega
    · intro e f
      let v := (e,f)
      refine ⟨label v,prime v,onFixed v,?_⟩
      intro b
      have mdiv : label v ∣ m := Finset.dvd_prod_of_mem label (Finset.mem_univ v)
      have addend := (mdiv.trans (dvd_mul_left m (bound+1))).modEq_zero_nat
      have hor := ((crt b).property v (Finset.mem_univ v)).add addend
      have offset : label v ∣ residue b v+(f b).toNat := by
        have pos := (prime v).pos
        cases h : f b with
        | false => simp [residue,v,h]
        | true =>
          change label v ∣ (if f b then label v-1 else 0)+Bool.toNat true
          rw [h]
          change label v ∣ label v-1+1
          rw [show label v-1+1=label v by omega]
      apply Nat.modEq_zero_iff_dvd.mp
      exact ((show Nat.ModEq (label v) ((crt b).val+(bound+1)*m) (residue b v) by
        simpa using hor).add_right _).trans offset.modEq_zero_nat

end QuasiprimeArrays
