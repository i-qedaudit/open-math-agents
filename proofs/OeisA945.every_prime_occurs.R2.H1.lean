import OMAReductions.R_OeisA945_every_prime_occurs_R2
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite certificate uses the A000945 table maintained by Ryan Propper. Larger minimum factors are proved from exact factorizations and primality certificates. The elliptic checker and modular order checker below are from the accepted proof OeisA231577.conjecture.R1.H1.R1.H2.R1.H1. The original proof credits the repeated-squaring code to the author of its earlier A231577 certificate. -/
/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP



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


namespace MullinPrefix
open OeisA945

private theorem prime_lower_in_product {p a : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hs : ∀ q ∈ xs, q.Prime ∧ a ≤ q) (hd : p ∣ xs.prod) : a ≤ p := by
  induction xs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons x xs ih =>
    rcases hp.dvd_mul.mp hd with hx | hr
    · have h := hs x (by simp)
      rw [((Nat.prime_dvd_prime_iff_eq hp h.1).mp hx)]
      exact h.2
    · exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)) hr

private theorem least_from_factors {v a : ℕ} (xs : List ℕ) (ha : a.Prime)
    (he : v = a*xs.prod) (hs : ∀ q ∈ xs, q.Prime ∧ a ≤ q) : v.minFac = a := by
  have hd : a ∣ v := he ▸ dvd_mul_right a _
  refine le_antisymm (Nat.minFac_le_of_dvd ha.two_le hd) ?_
  have hpr := Nat.minFac_prime (by intro h; exact ha.not_dvd_one (h ▸ hd) : v ≠ 1)
  have hdiv : v.minFac ∣ a*xs.prod := (Nat.minFac_dvd v).trans (dvd_of_eq he)
  rcases hpr.dvd_mul.mp hdiv with h | h
  · exact ((Nat.prime_dvd_prime_iff_eq hpr ha).1 h).ge
  · exact prime_lower_in_product hpr xs hs h

private theorem least_from_scan {v a : ℕ} (ha : 2 ≤ a) (hd : a ∣ v) (hv : 1 < v)
    (sc : (List.range' 2 (a-2)).all (fun d => v%d != 0) = true) : v.minFac = a := by
  apply le_antisymm (Nat.minFac_le_of_dvd ha hd)
  by_contra! hlt
  have hp := Nat.minFac_prime (by omega : v ≠ 1)
  have mem : v.minFac ∈ List.range' 2 (a-2) := by
    rw [List.mem_range'_1]
    have := hp.two_le
    omega
  have hn := (List.all_eq_true.mp sc) _ mem
  simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd v)] at hn

private theorem next_pair {i x p : ℕ} (h : b i = x) (hm : (x+1).minFac = p) :
    b (i+1) = x*p ∧ a (i+1) = p := by
  simp [b, a, h, hm]

end MullinPrefix

namespace MullinTrial

def tree (m : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo % m
  | k+1, lo => (tree m k lo * tree m k (lo+2^k)) % m

theorem divides_tree {m q : ℕ} (hd : q ∣ m) (k lo : ℕ) (hl : lo ≤ q) (hu : q < lo+2^k) :
    q ∣ tree m k lo := by
  induction k generalizing lo with
  | zero =>
    have he : q = lo := by simp only [pow_zero] at hu; omega
    subst lo
    exact (Nat.dvd_mod_iff hd).mpr dvd_rfl
  | succ k ih =>
    rw [tree, Nat.dvd_mod_iff hd]
    by_cases left : q < lo+2^k
    · exact dvd_mul_of_dvd_left (ih lo hl left) _
    · apply dvd_mul_of_dvd_right _ _
      apply ih (lo+2^k) (by omega)
      rw [pow_succ] at hu
      omega

end MullinTrial
namespace MullinPrefix

private def clearInterval (v lo hi : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ v → lo ≤ q → q < hi → False

private theorem clear_tree {v lo hi : ℕ} (k : ℕ) (hhi : lo+2^k=hi)
    (cert : v.gcd (MullinTrial.tree v k lo) = 1) : clearInterval v lo hi := by
  intro q hq hd hl hu
  have ht := MullinTrial.divides_tree hd k lo hl (by omega)
  exact hq.not_dvd_one (cert ▸ Nat.dvd_gcd hd ht)

private theorem clear_join {v lo mid hi : ℕ}
    (l : clearInterval v lo mid) (r : clearInterval v mid hi) : clearInterval v lo hi := by
  intro q hq hd hl hu
  by_cases hm : q < mid
  · exact l q hq hd hl hm
  · exact r q hq hd (Nat.le_of_not_gt hm) hu

private theorem least_from_intervals {v p : ℕ} (hp : 2 ≤ p) (hd : p ∣ v) (hv : 1 < v)
    (cert : clearInterval v 2 p) : v.minFac=p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp hd) ?_
  by_contra! hlt
  have hq := Nat.minFac_prime (by omega : v ≠ 1)
  exact cert _ hq (Nat.minFac_dvd _) hq.two_le hlt

end MullinPrefix

namespace MullinPrefix
open OeisA945
set_option maxRecDepth 250000 in
private theorem mf1 : Nat.minFac 2 = 2 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair1 : b 1 = 2 ∧ a 1 = 2 :=
  next_pair (rfl : b 0 = 1) mf1

set_option maxRecDepth 250000 in
private theorem mf2 : Nat.minFac 3 = 3 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair2 : b 2 = 6 ∧ a 2 = 3 :=
  next_pair pair1.1 mf2

set_option maxRecDepth 250000 in
private theorem mf3 : Nat.minFac 7 = 7 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair3 : b 3 = 42 ∧ a 3 = 7 :=
  next_pair pair2.1 mf3

set_option maxRecDepth 250000 in
private theorem mf4 : Nat.minFac 43 = 43 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair4 : b 4 = 1806 ∧ a 4 = 43 :=
  next_pair pair3.1 mf4

set_option maxRecDepth 250000 in
private theorem mf5 : Nat.minFac 1807 = 13 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair5 : b 5 = 23478 ∧ a 5 = 13 :=
  next_pair pair4.1 mf5

set_option maxRecDepth 250000 in
private theorem mf6 : Nat.minFac 23479 = 53 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair6 : b 6 = 1244334 ∧ a 6 = 53 :=
  next_pair pair5.1 mf6

set_option maxRecDepth 250000 in
private theorem mf7 : Nat.minFac 1244335 = 5 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair7 : b 7 = 6221670 ∧ a 7 = 5 :=
  next_pair pair6.1 mf7

private theorem pr2 : Nat.Prime 2 := by norm_num1

private theorem pr3 : Nat.Prime 3 := by norm_num1

private theorem pr5 : Nat.Prime 5 := by norm_num1

private theorem pr7 : Nat.Prime 7 := by norm_num1

private theorem pr13 : Nat.Prime 13 := by norm_num1

private theorem pr43 : Nat.Prime 43 := by norm_num1

private theorem pr53 : Nat.Prime 53 := by norm_num1

private theorem pr6221671 : Nat.Prime 6221671 := by
  apply PartialOrderPrime.sound (b:=11) (L:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (43, 1), (53, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr7
  · exact pr13
  · exact pr43
  · exact pr53

private theorem mf8 : Nat.minFac 6221671 = 6221671 := by
  apply least_from_factors (xs:=[]) pr6221671 (by decide +kernel)
  intro q hq
  simp at hq
private theorem pair8 : b 8 = 38709183810570 ∧ a 8 = 6221671 :=
  next_pair pair7.1 mf8

private theorem pr38709183810571 : Nat.Prime 38709183810571 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6221671, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr7
  · exact pr13
  · exact pr43
  · exact pr53
  · exact pr6221671

private theorem mf9 : Nat.minFac 38709183810571 = 38709183810571 := by
  apply least_from_factors (xs:=[]) pr38709183810571 (by decide +kernel)
  intro q hq
  simp at hq
private theorem pair9 : b 9 = 1498400911280533294827535470 ∧ a 9 = 38709183810571 :=
  next_pair pair8.1 mf9

set_option maxRecDepth 250000 in
private theorem mf10 : Nat.minFac 1498400911280533294827535471 = 139 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair10 : b 10 = 208277726667994127981027430330 ∧ a 10 = 139 :=
  next_pair pair9.1 mf10

set_option maxRecDepth 250000 in
private theorem mf11 : Nat.minFac 208277726667994127981027430331 = 2801 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair11 : b 11 = 583385912397051552474857832354330 ∧ a 11 = 2801 :=
  next_pair pair10.1 mf11

set_option maxRecDepth 250000 in
private theorem mf12 : Nat.minFac 583385912397051552474857832354331 = 11 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair12 : b 12 = 6417245036367567077223436155897630 ∧ a 12 = 11 :=
  next_pair pair11.1 mf12

set_option maxRecDepth 250000 in
private theorem mf13 : Nat.minFac 6417245036367567077223436155897631 = 17 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair13 : b 13 = 109093165618248640312798414650259710 ∧ a 13 = 17 :=
  next_pair pair12.1 mf13

private theorem clear14_2 : clearInterval 109093165618248640312798414650259711 2 4098 :=
  clear_tree 12 (by decide) (by decide +kernel)

private theorem clear14_4098 : clearInterval 109093165618248640312798414650259711 4098 5122 :=
  clear_tree 10 (by decide) (by decide +kernel)

private theorem clear14_5122 : clearInterval 109093165618248640312798414650259711 5122 5378 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear14_5378 : clearInterval 109093165618248640312798414650259711 5378 5442 :=
  clear_tree 6 (by decide) (by decide +kernel)

private theorem clear14_5442 : clearInterval 109093165618248640312798414650259711 5442 5458 :=
  clear_tree 4 (by decide) (by decide +kernel)

private theorem clear14_5458 : clearInterval 109093165618248640312798414650259711 5458 5466 :=
  clear_tree 3 (by decide) (by decide +kernel)

private theorem clear14_5466 : clearInterval 109093165618248640312798414650259711 5466 5470 :=
  clear_tree 2 (by decide) (by decide +kernel)

private theorem clear14_5470 : clearInterval 109093165618248640312798414650259711 5470 5471 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf14 : Nat.minFac 109093165618248640312798414650259711 = 5471 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join (clear_join clear14_2 clear14_4098) (clear_join clear14_5122 clear14_5378)) (clear_join (clear_join clear14_5442 clear14_5458) (clear_join clear14_5466 clear14_5470)))
private theorem pair14 : b 14 = 596848709097438311151320126551570873410 ∧ a 14 = 5471 :=
  next_pair pair13.1 mf14

private theorem pr31 : Nat.Prime 31 := by norm_num1

private theorem pr47 : Nat.Prime 47 := by norm_num1

private theorem pr251 : Nat.Prime 251 := by norm_num1

private theorem pr70783 : Nat.Prime 70783 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 1), (47, 1), (251, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr47
  · exact pr251

private theorem pr283133 : Nat.Prime 283133 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (70783, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact pr2
  · exact pr70783

private theorem pr52662739 : Nat.Prime 52662739 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (31, 1), (283133, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr31
  · exact pr283133

private theorem pr167 : Nat.Prime 167 := by norm_num1

private theorem pr19 : Nat.Prime 19 := by norm_num1

private theorem pr827 : Nat.Prime 827 := by norm_num1

private theorem pr1885561 : Nat.Prime 1885561 := by
  apply PartialOrderPrime.sound (b:=7) (L:=[(2, 3), (3, 1), (5, 1), (19, 1), (827, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr19
  · exact pr827

private theorem pr555463643869 : Nat.Prime 555463643869 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (3, 2), (7, 2), (167, 1), (1885561, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr7
  · exact pr167
  · exact pr1885561

set_option maxRecDepth 12000 in
private theorem pr674545728938150702527 : Nat.Prime 674545728938150702527 :=
  Hex.ECPP.compact_sound 674545728938150702527 0 529398243073737777916 150304437825179862499 555463643869 pr555463643869 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr11333415626130617914714237072849 : Nat.Prime 11333415626130617914714237072849 :=
  Hex.ECPP.compact_sound 11333415626130617914714237072849 0 8338190208963881420732417397024 2183855695904184265113682455335 674545728938150702527 pr674545728938150702527 (by decide +kernel)

private theorem mf15 : Nat.minFac 596848709097438311151320126551570873411 = 52662739 := by
  apply least_from_factors (xs:=[11333415626130617914714237072849]) pr52662739 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact ⟨pr11333415626130617914714237072849,by decide⟩
private theorem pair15 : b 15 = 31431687789685319348762761330032346946392869990 ∧ a 15 = 52662739 :=
  next_pair pair14.1 mf15

private theorem clear16_2 : clearInterval 31431687789685319348762761330032346946392869991 2 8194 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear16_8194 : clearInterval 31431687789685319348762761330032346946392869991 8194 16386 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear16_16386 : clearInterval 31431687789685319348762761330032346946392869991 16386 20482 :=
  clear_tree 12 (by decide) (by decide +kernel)

private theorem clear16_20482 : clearInterval 31431687789685319348762761330032346946392869991 20482 22530 :=
  clear_tree 11 (by decide) (by decide +kernel)

private theorem clear16_22530 : clearInterval 31431687789685319348762761330032346946392869991 22530 22786 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear16_22786 : clearInterval 31431687789685319348762761330032346946392869991 22786 22914 :=
  clear_tree 7 (by decide) (by decide +kernel)

private theorem clear16_22914 : clearInterval 31431687789685319348762761330032346946392869991 22914 22978 :=
  clear_tree 6 (by decide) (by decide +kernel)

private theorem clear16_22978 : clearInterval 31431687789685319348762761330032346946392869991 22978 22994 :=
  clear_tree 4 (by decide) (by decide +kernel)

private theorem clear16_22994 : clearInterval 31431687789685319348762761330032346946392869991 22994 23002 :=
  clear_tree 3 (by decide) (by decide +kernel)

private theorem clear16_23002 : clearInterval 31431687789685319348762761330032346946392869991 23002 23003 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf16 : Nat.minFac 31431687789685319348762761330032346946392869991 = 23003 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join (clear_join clear16_2 clear16_8194) (clear_join clear16_16386 (clear_join clear16_20482 clear16_22530))) (clear_join (clear_join clear16_22786 clear16_22914) (clear_join clear16_22978 (clear_join clear16_22994 clear16_23002))))
private theorem pair16 : b 16 = 723023114226131400979589798874734076807875188379970 ∧ a 16 = 23003 :=
  next_pair pair15.1 mf16

private theorem pr103 : Nat.Prime 103 := by norm_num1

private theorem pr11 : Nat.Prime 11 := by norm_num1

private theorem pr17 : Nat.Prime 17 := by norm_num1

private theorem pr683 : Nat.Prime 683 := by norm_num1

private theorem pr12516659 : Nat.Prime 12516659 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (7, 2), (11, 1), (17, 1), (683, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr7
  · exact pr11
  · exact pr17
  · exact pr683

private theorem pr4656197149 : Nat.Prime 4656197149 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 2), (3, 1), (31, 1), (12516659, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr31
  · exact pr12516659

private theorem pr30693651606209 : Nat.Prime 30693651606209 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 6), (103, 1), (4656197149, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr103
  · exact pr4656197149

private theorem pr541 : Nat.Prime 541 := by norm_num1

private theorem pr4229 : Nat.Prime 4229 := by norm_num1

private theorem pr283 : Nat.Prime 283 := by norm_num1

private theorem pr42451 : Nat.Prime 42451 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 1), (5, 2), (283, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr283

private theorem pr50941201 : Nat.Prime 50941201 := by
  apply PartialOrderPrime.sound (b:=21) (L:=[(2, 4), (3, 1), (5, 2), (42451, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr42451

private theorem pr2097860641464403 : Nat.Prime 2097860641464403 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 2), (541, 1), (4229, 1), (50941201, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr541
  · exact pr4229
  · exact pr50941201

set_option maxRecDepth 12000 in
private theorem pr14467985884803018511797649 : Nat.Prime 14467985884803018511797649 :=
  Hex.ECPP.compact_sound 14467985884803018511797649 0 7176703078162198159616183 4170605548465639059676372 2097860641464403 pr2097860641464403 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr23556112628836625540740261445212918019 : Nat.Prime 23556112628836625540740261445212918019 :=
  Hex.ECPP.compact_sound 23556112628836625540740261445212918019 23556112628836625540740261445062390019 17460894192346078286523565280439667864 10346952137631504856533088030487663819 14467985884803018511797649 pr14467985884803018511797649 (by decide +kernel)

private theorem mf17 : Nat.minFac 723023114226131400979589798874734076807875188379971 = 30693651606209 := by
  apply least_from_factors (xs:=[23556112628836625540740261445212918019]) pr30693651606209 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact ⟨pr23556112628836625540740261445212918019,by decide⟩
private theorem pair17 : b 17 = 22192219571293131353717477866257432857401785051319264643103233730 ∧ a 17 = 30693651606209 :=
  next_pair pair16.1 mf17

set_option maxRecDepth 250000 in
private theorem mf18 : Nat.minFac 22192219571293131353717477866257432857401785051319264643103233731 = 37 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair18 : b 18 = 821112124137845860087546681051525015723866046898812791794819648010 ∧ a 18 = 37 :=
  next_pair pair17.1 mf18

set_option maxRecDepth 250000 in
private theorem mf19 : Nat.minFac 821112124137845860087546681051525015723866046898812791794819648011 = 1741 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair19 : b 19 = 1429556208123989642412418771710705052375250787650833070514781007185410 ∧ a 19 = 1741 :=
  next_pair pair18.1 mf19

private theorem pr971 : Nat.Prime 971 := by norm_num1

private theorem pr2399 : Nat.Prime 2399 := by norm_num1

private theorem pr1313797957 : Nat.Prime 1313797957 := by
  apply PartialOrderPrime.sound (b:=11) (L:=[(2, 2), (3, 1), (47, 1), (971, 1), (2399, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr47
  · exact pr971
  · exact pr2399

private theorem pr2707 : Nat.Prime 2707 := by norm_num1

private theorem pr941 : Nat.Prime 941 := by norm_num1

private theorem pr18211 : Nat.Prime 18211 := by norm_num1

private theorem pr3221671589 : Nat.Prime 3221671589 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (47, 1), (941, 1), (18211, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr47
  · exact pr941
  · exact pr18211

private theorem pr209305559794153 : Nat.Prime 209305559794153 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 3), (3, 1), (2707, 1), (3221671589, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr2707
  · exact pr3221671589

set_option maxRecDepth 12000 in
private theorem pr1587086232579380268953381 : Nat.Prime 1587086232579380268953381 :=
  Hex.ECPP.compact_sound 1587086232579380268953381 1 777827139581613801263988 1398778560804970924556354 209305559794153 pr209305559794153 (by decide +kernel)

private theorem pr29 : Nat.Prime 29 := by norm_num1

private theorem pr4789 : Nat.Prime 4789 := by norm_num1

private theorem pr211 : Nat.Prime 211 := by norm_num1

private theorem pr1677451 : Nat.Prime 1677451 := by
  apply PartialOrderPrime.sound (b:=10) (L:=[(2, 1), (3, 1), (5, 2), (53, 1), (211, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr53
  · exact pr211

private theorem pr1397796433987 : Nat.Prime 1397796433987 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (29, 1), (4789, 1), (1677451, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr29
  · exact pr4789
  · exact pr1677451

set_option maxRecDepth 12000 in
private theorem pr137183176399922862037 : Nat.Prime 137183176399922862037 :=
  Hex.ECPP.compact_sound 137183176399922862037 0 33602692169998956707 92438657353060757315 1397796433987 pr1397796433987 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5341576948951756078988874544891 : Nat.Prime 5341576948951756078988874544891 :=
  Hex.ECPP.compact_sound 5341576948951756078988874544891 0 55951602746813357755204318663 650932375196980637334617708936 137183176399922862037 pr137183176399922862037 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr114267014091975965387119593225262259 : Nat.Prime 114267014091975965387119593225262259 :=
  Hex.ECPP.compact_sound 114267014091975965387119593225262259 114267014091975965387119593173594384 39722749666943416697887858966715854 106097347058407989049796059557539075 5341576948951756078988874544891 pr5341576948951756078988874544891 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr685602084551855791914910408118334683 : Nat.Prime 685602084551855791914910408118334683 :=
  Hex.ECPP.compact_sound 685602084551855791914910408118334683 685602084551855791914910407967806683 289215981975217989409003930942136393 421545540819106158699730539308764599 114267014091975965387119593225262259 pr114267014091975965387119593225262259 (by decide +kernel)

private theorem mf20 : Nat.minFac 1429556208123989642412418771710705052375250787650833070514781007185411 = 1313797957 := by
  apply least_from_factors (xs:=[1587086232579380268953381, 685602084551855791914910408118334683]) pr1313797957 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨pr1587086232579380268953381,by decide⟩
  · exact ⟨pr685602084551855791914910408118334683,by decide⟩
private theorem pair20 : b 20 = 1878148025649964394890596333701973692840182482178305317390356225542593978207370 ∧ a 20 = 1313797957 :=
  next_pair pair19.1 mf20

set_option maxRecDepth 250000 in
private theorem mf21 : Nat.minFac 1878148025649964394890596333701973692840182482178305317390356225542593978207371 = 887 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair21 : b 21 = 1665917298751518418267958947993650665549241861692156816525245972056280858669937190 ∧ a 21 = 887 :=
  next_pair pair20.1 mf21

set_option maxRecDepth 250000 in
private theorem mf22 : Nat.minFac 1665917298751518418267958947993650665549241861692156816525245972056280858669937191 = 71 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair22 : b 22 = 118280128211357807697025085307549197253996172180143133973292464015995940965565540490 ∧ a 22 = 71 :=
  next_pair pair21.1 mf22

private theorem clear23_2 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 2 4098 :=
  clear_tree 12 (by decide) (by decide +kernel)

private theorem clear23_4098 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 4098 6146 :=
  clear_tree 11 (by decide) (by decide +kernel)

private theorem clear23_6146 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 6146 6658 :=
  clear_tree 9 (by decide) (by decide +kernel)

private theorem clear23_6658 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 6658 6914 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear23_6914 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 6914 7042 :=
  clear_tree 7 (by decide) (by decide +kernel)

private theorem clear23_7042 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 7042 7106 :=
  clear_tree 6 (by decide) (by decide +kernel)

private theorem clear23_7106 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 7106 7122 :=
  clear_tree 4 (by decide) (by decide +kernel)

private theorem clear23_7122 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 7122 7126 :=
  clear_tree 2 (by decide) (by decide +kernel)

private theorem clear23_7126 : clearInterval 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 7126 7127 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf23 : Nat.minFac 118280128211357807697025085307549197253996172180143133973292464015995940965565540491 = 7127 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join (clear_join clear23_2 clear23_4098) (clear_join clear23_6146 clear23_6658)) (clear_join (clear_join clear23_6914 clear23_7042) (clear_join clear23_7106 (clear_join clear23_7122 clear23_7126))))
private theorem pair23 : b 23 = 842982473762347095456697782986903128829230719127880115827655391042003071261585607072230 ∧ a 23 = 7127 :=
  next_pair pair22.1 mf23

set_option maxRecDepth 250000 in
private theorem mf24 : Nat.minFac 842982473762347095456697782986903128829230719127880115827655391042003071261585607072231 = 109 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair24 : b 24 = 91885089640095833404780058345572441042386148384938932625214437623578334767512831170873070 ∧ a 24 = 109 :=
  next_pair pair23.1 mf24

set_option maxRecDepth 250000 in
private theorem mf25 : Nat.minFac 91885089640095833404780058345572441042386148384938932625214437623578334767512831170873071 = 23 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair25 : b 25 = 2113357061722204168309941341948166143974881412853595450379932065342301699652795116930080610 ∧ a 25 = 23 :=
  next_pair pair24.1 mf25

set_option maxRecDepth 250000 in
private theorem mf26 : Nat.minFac 2113357061722204168309941341948166143974881412853595450379932065342301699652795116930080611 = 97 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair26 : b 26 = 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819170 ∧ a 26 = 97 :=
  next_pair pair25.1 mf26

private theorem clear27_2 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 2 8194 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_8194 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 8194 16386 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_16386 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 16386 24578 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_24578 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 24578 32770 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_32770 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 32770 40962 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_40962 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 40962 49154 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_49154 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 49154 57346 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_57346 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 57346 65538 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_65538 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 65538 73730 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_73730 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 73730 81922 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_81922 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 81922 90114 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_90114 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 90114 98306 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_98306 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 98306 106498 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_106498 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 106498 114690 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_114690 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 114690 122882 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_122882 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 122882 131074 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_131074 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 131074 139266 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_139266 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 139266 147458 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_147458 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 147458 155650 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear27_155650 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 155650 157698 :=
  clear_tree 11 (by decide) (by decide +kernel)

private theorem clear27_157698 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 157698 158722 :=
  clear_tree 10 (by decide) (by decide +kernel)

private theorem clear27_158722 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 158722 158978 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear27_158978 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 158978 159106 :=
  clear_tree 7 (by decide) (by decide +kernel)

private theorem clear27_159106 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 159106 159170 :=
  clear_tree 6 (by decide) (by decide +kernel)

private theorem clear27_159170 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 159170 159202 :=
  clear_tree 5 (by decide) (by decide +kernel)

private theorem clear27_159202 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 159202 159218 :=
  clear_tree 4 (by decide) (by decide +kernel)

private theorem clear27_159218 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 159218 159226 :=
  clear_tree 3 (by decide) (by decide +kernel)

private theorem clear27_159226 : clearInterval 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 159226 159227 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf27 : Nat.minFac 204995634987053804326064310168972115965563497046798758686853410338203264866321126342217819171 = 159227 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join (clear_join (clear_join clear27_2 (clear_join clear27_8194 clear27_16386)) (clear_join (clear_join clear27_24578 clear27_32770) (clear_join clear27_40962 clear27_49154))) (clear_join (clear_join clear27_57346 (clear_join clear27_65538 clear27_73730)) (clear_join (clear_join clear27_81922 clear27_90114) (clear_join clear27_98306 clear27_106498)))) (clear_join (clear_join (clear_join clear27_114690 (clear_join clear27_122882 clear27_131074)) (clear_join (clear_join clear27_139266 clear27_147458) (clear_join clear27_155650 clear27_157698))) (clear_join (clear_join clear27_158722 (clear_join clear27_158978 clear27_159106)) (clear_join (clear_join clear27_159170 clear27_159202) (clear_join clear27_159218 clear27_159226)))))
private theorem pair27 : b 27 = 32640839972083616101426241915274923108848778944270625949431607967921091254869713984092316692981590 ∧ a 27 = 159227 :=
  next_pair pair26.1 mf27

private theorem pr263 : Nat.Prime 263 := by norm_num1

private theorem pr10151 : Nat.Prime 10151 := by norm_num1

private theorem pr13094791 : Nat.Prime 13094791 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 1), (3, 1), (5, 1), (43, 1), (10151, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr43
  · exact pr10151

private theorem pr107119999746433 : Nat.Prime 107119999746433 := by
  apply PartialOrderPrime.sound (b:=13) (L:=[(2, 7), (3, 5), (263, 1), (13094791, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr263
  · exact pr13094791

set_option maxRecDepth 12000 in
private theorem pr643679794963466223081509857 : Nat.Prime 643679794963466223081509857 :=
  Hex.ECPP.compact_sound 643679794963466223081509857 0 101810221413765713642189630 424699652814541803056849641 107119999746433 pr107119999746433 (by decide +kernel)

private theorem pr83 : Nat.Prime 83 := by norm_num1

private theorem pr67 : Nat.Prime 67 := by norm_num1

private theorem pr105727 : Nat.Prime 105727 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 1), (3, 1), (67, 1), (263, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr67
  · exact pr263

private theorem pr1057271 : Nat.Prime 1057271 := by
  apply PartialOrderPrime.sound (b:=13) (L:=[(2, 1), (5, 1), (105727, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr5
  · exact pr105727

private theorem pr383 : Nat.Prime 383 := by norm_num1

private theorem pr143243 : Nat.Prime 143243 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 1), (11, 1), (17, 1), (383, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr11
  · exact pr17
  · exact pr383

private theorem pr286487 : Nat.Prime 286487 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 1), (143243, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact pr2
  · exact pr143243

private theorem pr4010819 : Nat.Prime 4010819 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (7, 1), (286487, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr7
  · exact pr286487

private theorem pr2111780262244603 : Nat.Prime 2111780262244603 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (83, 1), (1057271, 1), (4010819, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr83
  · exact pr1057271
  · exact pr4010819

set_option maxRecDepth 12000 in
private theorem pr2496022367830647867616317307 : Nat.Prime 2496022367830647867616317307 :=
  Hex.ECPP.compact_sound 2496022367830647867616317307 0 870166079736110059437003778 2202112027557798814488550617 2111780262244603 pr2111780262244603 (by decide +kernel)

private theorem pr109 : Nat.Prime 109 := by norm_num1

private theorem pr137 : Nat.Prime 137 := by norm_num1

private theorem pr3083 : Nat.Prime 3083 := by norm_num1

private theorem pr1451 : Nat.Prime 1451 := by norm_num1

private theorem pr26119 : Nat.Prime 26119 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 2), (1451, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr1451

private theorem pr1932597049 : Nat.Prime 1932597049 := by
  apply PartialOrderPrime.sound (b:=7) (L:=[(2, 3), (3, 1), (3083, 1), (26119, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr3083
  · exact pr26119

private theorem pr23191164589 : Nat.Prime 23191164589 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 2), (3, 1), (1932597049, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr1932597049

private theorem pr695734937671 : Nat.Prime 695734937671 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 1), (5, 1), (23191164589, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr23191164589

private theorem pr12467291789089251601 : Nat.Prime 12467291789089251601 := by
  apply PartialOrderPrime.sound (b:=17) (L:=[(2, 4), (3, 1), (5, 2), (109, 1), (137, 1), (695734937671, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr109
  · exact pr137
  · exact pr695734937671

set_option maxRecDepth 12000 in
private theorem pr894876223944197773458889921759 : Nat.Prime 894876223944197773458889921759 :=
  Hex.ECPP.compact_sound 894876223944197773458889921759 0 567950491021388115492904657474 88684952550975860047525346463 12467291789089251601 pr12467291789089251601 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr8539816413010598501742241954423220676433 : Nat.Prime 8539816413010598501742241954423220676433 :=
  Hex.ECPP.compact_sound 8539816413010598501742241954423220676433 0 2870254625378336866383084408584013386523 5658506857456883412763996105504867847648 894876223944197773458889921759 pr894876223944197773458889921759 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr20316223246552213835636779619145529457704309 : Nat.Prime 20316223246552213835636779619145529457704309 :=
  Hex.ECPP.compact_sound 20316223246552213835636779619145529457704309 0 5527128588980131015565234627260217724363090 2890640911445935242339280248196871550059939 8539816413010598501742241954423220676433 pr8539816413010598501742241954423220676433 (by decide +kernel)

private theorem mf28 : Nat.minFac 32640839972083616101426241915274923108848778944270625949431607967921091254869713984092316692981591 = 643679794963466223081509857 := by
  apply least_from_factors (xs:=[2496022367830647867616317307, 20316223246552213835636779619145529457704309]) pr643679794963466223081509857 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨pr2496022367830647867616317307,by decide⟩
  · exact ⟨pr20316223246552213835636779619145529457704309,by decide⟩
private theorem pair28 : b 28 = 21010249180666094569052503746125873711733988256859070017267798713596976643298037544232424110733238484973548134278212304532630 ∧ a 28 = 643679794963466223081509857 :=
  next_pair pair27.1 mf28

set_option maxRecDepth 250000 in
private theorem mf29 : Nat.minFac 21010249180666094569052503746125873711733988256859070017267798713596976643298037544232424110733238484973548134278212304532631 = 103 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair29 : b 29 = 2164055665608607740612407885850964992308600790456484211778583267500488594259697867055939683405523563952275457830655867366860890 ∧ a 29 = 103 :=
  next_pair pair28.1 mf29

private theorem pr37 : Nat.Prime 37 := by norm_num1

private theorem pr6983 : Nat.Prime 6983 := by norm_num1

private theorem pr28420811 : Nat.Prime 28420811 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 1), (5, 1), (11, 1), (37, 1), (6983, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr5
  · exact pr11
  · exact pr37
  · exact pr6983

private theorem pr1079990819 : Nat.Prime 1079990819 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (19, 1), (28420811, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr19
  · exact pr28420811

private theorem pr59 : Nat.Prime 59 := by norm_num1

private theorem pr61 : Nat.Prime 61 := by norm_num1

private theorem pr1979 : Nat.Prime 1979 := by norm_num1

private theorem pr1861 : Nat.Prime 1861 := by norm_num1

private theorem pr15787 : Nat.Prime 15787 := by norm_num1

private theorem pr94723 : Nat.Prime 94723 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (15787, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr15787

private theorem pr508742645659 : Nat.Prime 508742645659 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (13, 1), (37, 1), (1861, 1), (94723, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr13
  · exact pr37
  · exact pr1861
  · exact pr94723

private theorem pr14493917212148881757 : Nat.Prime 14493917212148881757 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (59, 1), (61, 1), (1979, 1), (508742645659, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr59
  · exact pr61
  · exact pr1979
  · exact pr508742645659

private theorem pr2434978091641012135177 : Nat.Prime 2434978091641012135177 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 3), (3, 1), (7, 1), (14493917212148881757, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr7
  · exact pr14493917212148881757

private theorem pr823 : Nat.Prime 823 := by norm_num1

private theorem pr74071 : Nat.Prime 74071 := by
  apply PartialOrderPrime.sound (b:=14) (L:=[(2, 1), (3, 2), (5, 1), (823, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr823

private theorem pr127 : Nat.Prime 127 := by norm_num1

private theorem pr388621 : Nat.Prime 388621 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (3, 2), (5, 1), (17, 1), (127, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr17
  · exact pr127

private theorem pr51297973 : Nat.Prime 51297973 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (3, 1), (11, 1), (388621, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr11
  · exact pr388621

private theorem pr2371007906643793 : Nat.Prime 2371007906643793 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 4), (3, 1), (13, 1), (74071, 1), (51297973, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr13
  · exact pr74071
  · exact pr51297973

set_option maxRecDepth 12000 in
private theorem pr97502405699465862614251 : Nat.Prime 97502405699465862614251 :=
  Hex.ECPP.compact_sound 97502405699465862614251 0 44008822153268233368947 82194290464271967856471 2371007906643793 pr2371007906643793 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr634787754765474014711154334297 : Nat.Prime 634787754765474014711154334297 :=
  Hex.ECPP.compact_sound 634787754765474014711154334297 0 244902996255520586120375301420 178539367652109103063596104559 97502405699465862614251 pr97502405699465862614251 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr11344513582293823700531297883296374847034721 : Nat.Prime 11344513582293823700531297883296374847034721 :=
  Hex.ECPP.compact_sound 11344513582293823700531297883296374847034721 0 9131428040747822627406080566044379485404232 8835265885349131090351839574941238420706146 634787754765474014711154334297 pr634787754765474014711154334297 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr1134451358229382370053180042248045087852606091 : Nat.Prime 1134451358229382370053180042248045087852606091 :=
  Hex.ECPP.compact_sound 1134451358229382370053180042248045087852606091 0 1119758553140928597692126935439853747617553633 461637811699569107009999830761374405190999291 11344513582293823700531297883296374847034721 pr11344513582293823700531297883296374847034721 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr21728317756785512849559399799486902044635526621769471061 : Nat.Prime 21728317756785512849559399799486902044635526621769471061 :=
  Hex.ECPP.compact_sound 21728317756785512849559399799486902044635526621769471061 0 2844806511763934594692316731402990306163966565221277818 4884754408035520624564017441773658038046089941452856478 1134451358229382370053180042248045087852606091 pr1134451358229382370053180042248045087852606091 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5861198149411709925160366315038271874954105056501323475360038392952391 : Nat.Prime 5861198149411709925160366315038271874954105056501323475360038392952391 :=
  Hex.ECPP.compact_sound 5861198149411709925160366315038271874954105056501323475360038392952391 0 3026476319509993102425081202930397509390000186990920981730574990283919 3993551739895006212283521426598051547376725216436018805895882088455942 21728317756785512849559399799486902044635526621769471061 pr21728317756785512849559399799486902044635526621769471061 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5834963426494943111535348515412160570160867958440338818796682566561017401317 : Nat.Prime 5834963426494943111535348515412160570160867958440338818796682566561017401317 :=
  Hex.ECPP.compact_sound 5834963426494943111535348515412160570160867958440338818796682566561017401317 0 3332933137988662362548878720028674509103648616634400262133428001306506093470 94551300617900040090016226734609804092613319877490229927738689057675379171 5861198149411709925160366315038271874954105056501323475360038392952391 pr5861198149411709925160366315038271874954105056501323475360038392952391 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr3267579518837168142459795168630809919288068070783866981815257427639966665822133 : Nat.Prime 3267579518837168142459795168630809919288068070783866981815257427639966665822133 :=
  Hex.ECPP.compact_sound 3267579518837168142459795168630809919288068070783866981815257427639966665822133 3267579518837168142459795168630809919288068070783866981815257427637613805981621 2013083191848858362919671408157903210097201870491706015993281965118255110470459 1985769057895122689154295442470357949272342751096272400345766834683595845872334 5834963426494943111535348515412160570160867958440338818796682566561017401317 pr5834963426494943111535348515412160570160867958440338818796682566561017401317 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr32601621133294077707764114335980179807712843207581194599780881517361939172870144820401 : Nat.Prime 32601621133294077707764114335980179807712843207581194599780881517361939172870144820401 :=
  Hex.ECPP.compact_sound 32601621133294077707764114335980179807712843207581194599780881517361939172870144820401 8005589300577527541753481262104955429799823943840234004110946349774761673061828788855 23337812827934620316780230922800201922555938684656004932557127994100676831392846221977 848711699802673650024101264117752633900749765259449372258999592933032819338950679714 3267579518837168142459795168630809919288068070783866981815257427639966665822133 pr3267579518837168142459795168630809919288068070783866981815257427639966665822133 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr64079725199092574909563261763713810658892286398710069529501760529589306092264590937990725813 : Nat.Prime 64079725199092574909563261763713810658892286398710069529501760529589306092264590937990725813 :=
  Hex.ECPP.compact_sound 64079725199092574909563261763713810658892286398710069529501760529589306092264590937990725813 18414399659824512770734459114172983572990856229136714932692182629668980975118226716395552216 7562575453853095855401314210868228704878212157193545716464093258973219410920690148915751079 5277482750407719970811818572081232577821287791707304358530174737852765288274197505083138539 32601621133294077707764114335980179807712843207581194599780881517361939172870144820401 pr32601621133294077707764114335980179807712843207581194599780881517361939172870144820401 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr822911831006746846988611407569612756481494741933492587627928501694906928664977226688442425641057 : Nat.Prime 822911831006746846988611407569612756481494741933492587627928501694906928664977226688442425641057 :=
  Hex.ECPP.compact_sound 822911831006746846988611407569612756481494741933492587627928501694906928664977226688442425641057 21775590763931812071160166313945938912881283799747213195072370049951161855553190692845336998846 477875752239734956188495233940059424632819119265136234387594956749124322221197842709466875792748 453996562909041658793435386257655191789529577520896376319089654843352614356693951709947922765962 64079725199092574909563261763713810658892286398710069529501760529589306092264590937990725813 pr64079725199092574909563261763713810658892286398710069529501760529589306092264590937990725813 (by decide +kernel)

private theorem mf30 : Nat.minFac 2164055665608607740612407885850964992308600790456484211778583267500488594259697867055939683405523563952275457830655867366860891 = 1079990819 := by
  apply least_from_factors (xs:=[2434978091641012135177, 822911831006746846988611407569612756481494741933492587627928501694906928664977226688442425641057]) pr1079990819 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨pr2434978091641012135177,by decide⟩
  · exact ⟨pr822911831006746846988611407569612756481494741933492587627928501694906928664977226688442425641057,by decide⟩
private theorem pair30 : b 30 = 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168910 ∧ a 30 = 1079990819 :=
  next_pair pair29.1 mf30

private theorem clear31_2 : clearInterval 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168911 2 8194 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear31_8194 : clearInterval 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168911 8194 9218 :=
  clear_tree 10 (by decide) (by decide +kernel)

private theorem clear31_9218 : clearInterval 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168911 9218 9474 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear31_9474 : clearInterval 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168911 9474 9538 :=
  clear_tree 6 (by decide) (by decide +kernel)

private theorem clear31_9538 : clearInterval 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168911 9538 9539 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf31 : Nat.minFac 2337160250662230407233733954202242193983694468429145767739321589727548759814689798134297417495732102956616848616129993504691466050168911 = 9539 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join clear31_2 clear31_8194) (clear_join clear31_9218 (clear_join clear31_9474 clear31_9538)))
private theorem pair31 : b 31 = 22294171631067015854602588189135188288410461534345621478465388644411087619872325984403063065491788530103168118949264008041251894652561232490 ∧ a 31 = 9539 :=
  next_pair pair30.1 mf31

private theorem pr9161 : Nat.Prime 9161 := by norm_num1

private theorem pr953 : Nat.Prime 953 := by norm_num1

private theorem pr28591 : Nat.Prime 28591 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 1), (5, 1), (953, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr953

private theorem pr3143065813 : Nat.Prime 3143065813 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (3, 1), (9161, 1), (28591, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr9161
  · exact pr28591

private theorem pr179 : Nat.Prime 179 := by norm_num1

private theorem pr887 : Nat.Prime 887 := by norm_num1

private theorem pr30091 : Nat.Prime 30091 := by
  apply PartialOrderPrime.sound (b:=21) (L:=[(2, 1), (3, 1), (5, 1), (17, 1), (59, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr17
  · exact pr59

private theorem pr638977 : Nat.Prime 638977 := by
  apply PartialOrderPrime.sound (b:=7) (L:=[(2, 14), (3, 1), (13, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr13

private theorem pr44619739642476542377 : Nat.Prime 44619739642476542377 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 3), (3, 2), (7, 1), (29, 1), (179, 1), (887, 1), (30091, 1), (638977, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr7
  · exact pr29
  · exact pr179
  · exact pr887
  · exact pr30091
  · exact pr638977

set_option maxRecDepth 12000 in
private theorem pr661115791529576703183069458703247 : Nat.Prime 661115791529576703183069458703247 :=
  Hex.ECPP.compact_sound 661115791529576703183069458703247 0 353965650357554127505159581865403 474452072959142093446876017000459 44619739642476542377 pr44619739642476542377 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr39610159922030791074362171810144391935493977857 : Nat.Prime 39610159922030791074362171810144391935493977857 :=
  Hex.ECPP.compact_sound 39610159922030791074362171810144391935493977857 0 4893763534734540434264420816594144217997077496 36384910847784478478007339295590758532715396547 661115791529576703183069458703247 pr661115791529576703183069458703247 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr150636923251404112055515373295966393475177421307967477 : Nat.Prime 150636923251404112055515373295966393475177421307967477 :=
  Hex.ECPP.compact_sound 150636923251404112055515373295966393475177421307967477 0 72383931229805154282757866193440036661430438063816818 112043769348621960101493899198231490224368122488934646 39610159922030791074362171810144391935493977857 pr39610159922030791074362171810144391935493977857 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr244182452590526065641990420111132896614761399628960410697 : Nat.Prime 244182452590526065641990420111132896614761399628960410697 :=
  Hex.ECPP.compact_sound 244182452590526065641990420111132896614761399628960410697 0 121622952863525235799376713635848677906917675622432076162 64532138260566426216340545214771363210835199395678681347 150636923251404112055515373295966393475177421307967477 pr150636923251404112055515373295966393475177421307967477 (by decide +kernel)

private theorem pr3373 : Nat.Prime 3373 := by norm_num1

private theorem pr11657 : Nat.Prime 11657 := by norm_num1

private theorem pr29961124483 : Nat.Prime 29961124483 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (127, 1), (3373, 1), (11657, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr127
  · exact pr3373
  · exact pr11657

set_option maxRecDepth 12000 in
private theorem pr112108272909977289601 : Nat.Prime 112108272909977289601 :=
  Hex.ECPP.compact_sound 112108272909977289601 0 59500380143106443153 35495136400432051207 29961124483 pr29961124483 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr12015204149133390331519501 : Nat.Prime 12015204149133390331519501 :=
  Hex.ECPP.compact_sound 12015204149133390331519501 0 7043838464937583069705352 8758399278773790005123574 112108272909977289601 pr112108272909977289601 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr1023105043079339728812137253214748029 : Nat.Prime 1023105043079339728812137253214748029 :=
  Hex.ECPP.compact_sound 1023105043079339728812137253214748029 0 878040112546455106965346446787886209 3618068505863216229570834752656945 12015204149133390331519501 pr12015204149133390331519501 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr6342228162048826978998568014551433083269 : Nat.Prime 6342228162048826978998568014551433083269 :=
  Hex.ECPP.compact_sound 6342228162048826978998568014551433083269 0 4111322495864153838599902577133278045782 1658849947612544772798714489098639017038 1023105043079339728812137253214748029 pr1023105043079339728812137253214748029 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr4464226091126635882601697610242392074773048350113 : Nat.Prime 4464226091126635882601697610242392074773048350113 :=
  Hex.ECPP.compact_sound 4464226091126635882601697610242392074773048350113 0 1677501733986622690181306740160465302659526623129 4284065669413198208195071897813811613674393187720 6342228162048826978998568014551433083269 pr6342228162048826978998568014551433083269 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr545657074448270920082885395573563253752580603427066457759485521 : Nat.Prime 545657074448270920082885395573563253752580603427066457759485521 :=
  Hex.ECPP.compact_sound 545657074448270920082885395573563253752580603427066457759485521 0 110708457485112202741188847674402007062839378666630546155338483 413935044292185718056614219195771475971963228231530918772848379 4464226091126635882601697610242392074773048350113 pr4464226091126635882601697610242392074773048350113 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr228728189794583450766206088064497823584252457086384529437906282417312733 : Nat.Prime 228728189794583450766206088064497823584252457086384529437906282417312733 :=
  Hex.ECPP.compact_sound 228728189794583450766206088064497823584252457086384529437906282417312733 0 188304580001231208826178645155560406519886202090681796200963830089027681 161081072608326614232177004123236386107050583742933900722141164625509166 545657074448270920082885395573563253752580603427066457759485521 pr545657074448270920082885395573563253752580603427066457759485521 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr29048480103912098247308173184191223597433868803101218570314950388134121031 : Nat.Prime 29048480103912098247308173184191223597433868803101218570314950388134121031 :=
  Hex.ECPP.compact_sound 29048480103912098247308173184191223597433868803101218570314950388134121031 0 23599561459474289627200348099111407289012442398435446334098064479853986093 6203667216721733205824125613654185101430556425381130892704115282931886913 228728189794583450766206088064497823584252457086384529437906282417312733 pr228728189794583450766206088064497823584252457086384529437906282417312733 (by decide +kernel)

private theorem mf32 : Nat.minFac 22294171631067015854602588189135188288410461534345621478465388644411087619872325984403063065491788530103168118949264008041251894652561232491 = 3143065813 := by
  apply least_from_factors (xs:=[244182452590526065641990420111132896614761399628960410697, 29048480103912098247308173184191223597433868803101218570314950388134121031]) pr3143065813 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨pr244182452590526065641990420111132896614761399628960410697,by decide⟩
  · exact ⟨pr29048480103912098247308173184191223597433868803101218570314950388134121031,by decide⟩
private theorem pair32 : b 32 = 70072048682761186244530373638588388344620905760153248195203078752006903016168247226368838733630220561192789077660949185185815923803942722728463864370 ∧ a 32 = 3143065813 :=
  next_pair pair31.1 mf32

set_option maxRecDepth 250000 in
private theorem mf33 : Nat.minFac 70072048682761186244530373638588388344620905760153248195203078752006903016168247226368838733630220561192789077660949185185815923803942722728463864371 = 29 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair33 : b 33 = 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066730 ∧ a 33 = 29 :=
  next_pair pair32.1 mf33

private theorem clear34_2 : clearInterval 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 2 2050 :=
  clear_tree 11 (by decide) (by decide +kernel)

private theorem clear34_2050 : clearInterval 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 2050 3074 :=
  clear_tree 10 (by decide) (by decide +kernel)

private theorem clear34_3074 : clearInterval 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 3074 3586 :=
  clear_tree 9 (by decide) (by decide +kernel)

private theorem clear34_3586 : clearInterval 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 3586 3842 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear34_3842 : clearInterval 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 3842 3846 :=
  clear_tree 2 (by decide) (by decide +kernel)

private theorem clear34_3846 : clearInterval 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 3846 3847 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf34 : Nat.minFac 2032089411800074401091380835519063261994006267044444197660889283808200187468879169564696323275276396274590883252167526370388661790314338959125452066731 = 3847 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join clear34_2 (clear_join clear34_2050 clear34_3074)) (clear_join clear34_3586 (clear_join clear34_3842 clear34_3846)))
private theorem pair34 : b 34 = 7817447967194886220998542074241836368890942109319976828401441074810146121192778165315386755639988296468351127871088473946885181907339261975755614100710310 ∧ a 34 = 3847 :=
  next_pair pair33.1 mf34

set_option maxRecDepth 250000 in
private theorem mf35 : Nat.minFac 7817447967194886220998542074241836368890942109319976828401441074810146121192778165315386755639988296468351127871088473946885181907339261975755614100710311 = 89 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair35 : b 35 = 695752869080344873668870244607523436831293847729477937727728255658103004786157256713069421251958958385683250380526874181272781189753194315842249654963217590 ∧ a 35 = 89 :=
  next_pair pair34.1 mf35

set_option maxRecDepth 250000 in
private theorem mf36 : Nat.minFac 695752869080344873668870244607523436831293847729477937727728255658103004786157256713069421251958958385683250380526874181272781189753194315842249654963217591 = 19 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair36 : b 36 = 13219304512526552599708534647542945299794583106860080816826836857503957090936987877548319003787220209327981757230010609444182842605310692001002743444301134210 ∧ a 36 = 19 :=
  next_pair pair35.1 mf36

set_option maxRecDepth 250000 in
private theorem mf37 : Nat.minFac 13219304512526552599708534647542945299794583106860080816826836857503957090936987877548319003787220209327981757230010609444182842605310692001002743444301134211 = 577 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair37 : b 37 = 7627538703727820850031824491632279437981474452658266631309084866779783241470642005345380065185226060782245473921716121649293500183264269284578582967361754439170 ∧ a 37 = 577 :=
  next_pair pair36.1 mf37

set_option maxRecDepth 250000 in
private theorem mf38 : Nat.minFac 7627538703727820850031824491632279437981474452658266631309084866779783241470642005345380065185226060782245473921716121649293500183264269284578582967361754439171 = 223 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair38 : b 38 = 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934910 ∧ a 38 = 223 :=
  next_pair pair37.1 mf38

private theorem clear39_2 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 2 8194 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_8194 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 8194 16386 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_16386 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 16386 24578 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_24578 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 24578 32770 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_32770 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 32770 40962 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_40962 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 40962 49154 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_49154 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 49154 57346 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_57346 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 57346 65538 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_65538 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 65538 73730 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_73730 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 73730 81922 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_81922 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 81922 90114 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_90114 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 90114 98306 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_98306 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 98306 106498 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_106498 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 106498 114690 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_114690 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 114690 122882 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_122882 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 122882 131074 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_131074 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 131074 139266 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear39_139266 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 139266 139522 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear39_139522 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 139522 139650 :=
  clear_tree 7 (by decide) (by decide +kernel)

private theorem clear39_139650 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 139650 139682 :=
  clear_tree 5 (by decide) (by decide +kernel)

private theorem clear39_139682 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 139682 139698 :=
  clear_tree 4 (by decide) (by decide +kernel)

private theorem clear39_139698 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 139698 139702 :=
  clear_tree 2 (by decide) (by decide +kernel)

private theorem clear39_139702 : clearInterval 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 139702 139703 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf39 : Nat.minFac 1700941130931304049557096861633998314669868802942793458781925925291891662847953167192019754536305411554440740684542695127792450540867932050461024001721671239934911 = 139703 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join (clear_join (clear_join clear39_2 clear39_8194) (clear_join clear39_16386 (clear_join clear39_24578 clear39_32770))) (clear_join (clear_join clear39_40962 (clear_join clear39_49154 clear39_57346)) (clear_join clear39_65538 (clear_join clear39_73730 clear39_81922)))) (clear_join (clear_join (clear_join clear39_90114 (clear_join clear39_98306 clear39_106498)) (clear_join clear39_114690 (clear_join clear39_122882 clear39_131074))) (clear_join (clear_join clear39_139266 (clear_join clear39_139522 clear39_139650)) (clear_join clear39_139682 (clear_join clear39_139698 clear39_139702)))))
private theorem pair39 : b 39 = 237626578814495969635275102860854466554324681377517074572211397541053140974847601316226735767985474910390034795852668137437988717910872711245556436112522637232626731730 ∧ a 39 = 139703 :=
  next_pair pair38.1 mf39

set_option maxRecDepth 250000 in
private theorem mf40 : Nat.minFac 237626578814495969635275102860854466554324681377517074572211397541053140974847601316226735767985474910390034795852668137437988717910872711245556436112522637232626731731 = 457 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair40 : b 40 = 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400610 ∧ a 40 = 457 :=
  next_pair pair39.1 mf40

private theorem clear41_2 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 2 8194 :=
  clear_tree 13 (by decide) (by decide +kernel)

private theorem clear41_8194 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 8194 9218 :=
  clear_tree 10 (by decide) (by decide +kernel)

private theorem clear41_9218 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9218 9474 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear41_9474 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9474 9602 :=
  clear_tree 7 (by decide) (by decide +kernel)

private theorem clear41_9602 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9602 9634 :=
  clear_tree 5 (by decide) (by decide +kernel)

private theorem clear41_9634 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9634 9642 :=
  clear_tree 3 (by decide) (by decide +kernel)

private theorem clear41_9642 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9642 9646 :=
  clear_tree 2 (by decide) (by decide +kernel)

private theorem clear41_9646 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9646 9648 :=
  clear_tree 1 (by decide) (by decide +kernel)

private theorem clear41_9648 : clearInterval 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 9648 9649 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf41 : Nat.minFac 108595346518224658123320722007410491215326379389525303079500608676261285425505353801515618245969362034048245901704669338809160844085268829039219291303422845215310416400611 = 9649 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join (clear_join clear41_2 clear41_8194) (clear_join clear41_9218 clear41_9474)) (clear_join (clear_join clear41_9602 clear41_9634) (clear_join clear41_9642 (clear_join clear41_9646 clear41_9648))))
private theorem pair41 : b 41 = 1047836498554349726231921646649503829736684234729529649414101373117245143070701158830824200455358374266531524705548354450169592984578758931399426941786727033482530207849485890 ∧ a 41 = 9649 :=
  next_pair pair40.1 mf41

set_option maxRecDepth 250000 in
private theorem mf42 : Nat.minFac 1047836498554349726231921646649503829736684234729529649414101373117245143070701158830824200455358374266531524705548354450169592984578758931399426941786727033482530207849485891 = 61 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair42 : b 42 = 63918026411815333300147220445619733613937738318501308614260183760151953727312770688680276227776860830258423007038449621460345172059304294815365043448990349042434342678818639290 ∧ a 42 = 61 :=
  next_pair pair41.1 mf42

private theorem clear43_2 : clearInterval 63918026411815333300147220445619733613937738318501308614260183760151953727312770688680276227776860830258423007038449621460345172059304294815365043448990349042434342678818639291 2 4098 :=
  clear_tree 12 (by decide) (by decide +kernel)

private theorem clear43_4098 : clearInterval 63918026411815333300147220445619733613937738318501308614260183760151953727312770688680276227776860830258423007038449621460345172059304294815365043448990349042434342678818639291 4098 4354 :=
  clear_tree 8 (by decide) (by decide +kernel)

private theorem clear43_4354 : clearInterval 63918026411815333300147220445619733613937738318501308614260183760151953727312770688680276227776860830258423007038449621460345172059304294815365043448990349042434342678818639291 4354 4356 :=
  clear_tree 1 (by decide) (by decide +kernel)

private theorem clear43_4356 : clearInterval 63918026411815333300147220445619733613937738318501308614260183760151953727312770688680276227776860830258423007038449621460345172059304294815365043448990349042434342678818639291 4356 4357 :=
  clear_tree 0 (by decide) (by decide +kernel)

private theorem mf43 : Nat.minFac 63918026411815333300147220445619733613937738318501308614260183760151953727312770688680276227776860830258423007038449621460345172059304294815365043448990349042434342678818639291 = 4357 :=
  least_from_intervals (by decide) (by decide) (by decide) (clear_join (clear_join clear43_2 clear43_4098) (clear_join clear43_4354 clear43_4356))
private theorem pair43 : b 43 = 278490841076279407188741439481565179355926725853710201632331620642982062389901741890579963524423782637435949041666525000702723914662388812510545494307250950777886431051612811386530 ∧ a 43 = 4357 :=
  next_pair pair42.1 mf43

private theorem pr23 : Nat.Prime 23 := by norm_num1

private theorem pr659 : Nat.Prime 659 := by norm_num1

private theorem pr8912317 : Nat.Prime 8912317 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 2), (3, 1), (7, 2), (23, 1), (659, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr7
  · exact pr23
  · exact pr659

private theorem pr35649269 : Nat.Prime 35649269 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (8912317, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact pr2
  · exact pr8912317

private theorem pr362196573041 : Nat.Prime 362196573041 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 4), (5, 1), (127, 1), (35649269, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr5
  · exact pr127
  · exact pr35649269

private theorem pr180373893374419 : Nat.Prime 180373893374419 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 1), (83, 1), (362196573041, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr83
  · exact pr362196573041

set_option maxRecDepth 12000 in
private theorem pr26397106688061140539874131 : Nat.Prime 26397106688061140539874131 :=
  Hex.ECPP.compact_sound 26397106688061140539874131 0 15323431003651045201616591 21854552957145864947824464 180373893374419 pr180373893374419 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr2008985038452213307645416132163597 : Nat.Prime 2008985038452213307645416132163597 :=
  Hex.ECPP.compact_sound 2008985038452213307645416132163597 0 1401476671920642038006163358530667 714455502190629116626998194215081 26397106688061140539874131 pr26397106688061140539874131 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr26797851427914073302709764630860698369 : Nat.Prime 26797851427914073302709764630860698369 :=
  Hex.ECPP.compact_sound 26797851427914073302709764630860698369 0 19393888204801534415134486834638460626 22058701789066379574237989957627576297 2008985038452213307645416132163597 pr2008985038452213307645416132163597 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr321387663356296427252938539912636383376229776377 : Nat.Prime 321387663356296427252938539912636383376229776377 :=
  Hex.ECPP.compact_sound 321387663356296427252938539912636383376229776377 1 286356218508966119415784891789183919217747146675 231244752126082402974740278310466158722736703735 26797851427914073302709764630860698369 pr26797851427914073302709764630860698369 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5101665731897033136065647407096059853788814218085513252893 : Nat.Prime 5101665731897033136065647407096059853788814218085513252893 :=
  Hex.ECPP.compact_sound 5101665731897033136065647407096059853788814218085513252893 1 356230132700552601622192777594782778011182252546162366231 2975955127448075033181819685661287293701611016667819448113 321387663356296427252938539912636383376229776377 pr321387663356296427252938539912636383376229776377 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr196408702505697037295270651324357967853902505168611356648502384887 : Nat.Prime 196408702505697037295270651324357967853902505168611356648502384887 :=
  Hex.ECPP.compact_sound 196408702505697037295270651324357967853902505168611356648502384887 196408702505697037295270651324357967853902505168611356648450717012 190882299396218707979492650476807120744407237363890085343344874126 87809637555545082766455879863052219305074823022704496304379655495 5101665731897033136065647407096059853788814218085513252893 pr5101665731897033136065647407096059853788814218085513252893 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr87991098722552272708281251793312351581099392851768893748012603709343 : Nat.Prime 87991098722552272708281251793312351581099392851768893748012603709343 :=
  Hex.ECPP.compact_sound 87991098722552272708281251793312351581099392851768893748012603709343 87991098722552272708281251793312351581099392851768893748012552041468 72305467383045207841914212558324752719945712226010212627581135931869 78650745728212231677489516096291454681412445389026872584498515391126 196408702505697037295270651324357967853902505168611356648502384887 pr196408702505697037295270651324357967853902505168611356648502384887 (by decide +kernel)

private theorem pr1723 : Nat.Prime 1723 := by norm_num1

private theorem pr4987 : Nat.Prime 4987 := by norm_num1

private theorem pr1069 : Nat.Prime 1069 := by norm_num1

private theorem pr3809917 : Nat.Prime 3809917 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (3, 4), (11, 1), (1069, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr11
  · exact pr1069

private theorem pr15239669 : Nat.Prime 15239669 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 2), (3809917, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact pr2
  · exact pr3809917

private theorem pr3142761482137657 : Nat.Prime 3142761482137657 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 3), (3, 1), (1723, 1), (4987, 1), (15239669, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr1723
  · exact pr4987
  · exact pr15239669

set_option maxRecDepth 12000 in
private theorem pr51811478026607780303980123 : Nat.Prime 51811478026607780303980123 :=
  Hex.ECPP.compact_sound 51811478026607780303980123 0 7883763285208334537233537 16403999271534371766985051 3142761482137657 pr3142761482137657 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr355776830101756892813861354252828101183 : Nat.Prime 355776830101756892813861354252828101183 :=
  Hex.ECPP.compact_sound 355776830101756892813861354252828101183 0 274316833393023380068354065197912780125 140740393074637821678701638626580689953 51811478026607780303980123 pr51811478026607780303980123 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr292787057497090822285147020738149057081857421063 : Nat.Prime 292787057497090822285147020738149057081857421063 :=
  Hex.ECPP.compact_sound 292787057497090822285147020738149057081857421063 292787057497090822285147020738149057081805753188 251458624810057997701103586787771697917819520134 30660166256133954218412659183000201868586786114 355776830101756892813861354252828101183 pr355776830101756892813861354252828101183 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr2543733955534725064013357396449336561312357354251991 : Nat.Prime 2543733955534725064013357396449336561312357354251991 :=
  Hex.ECPP.compact_sound 2543733955534725064013357396449336561312357354251991 215319330565379445418418572044248246201378242541041 1392187537209063781133017685102237036323661721175430 285191438614897273080877908520904095554176980584061 292787057497090822285147020738149057081857421063 pr292787057497090822285147020738149057081857421063 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr28075191667236760531515425594019603589210950448066342093 : Nat.Prime 28075191667236760531515425594019603589210950448066342093 :=
  Hex.ECPP.compact_sound 28075191667236760531515425594019603589210950448066342093 0 17065580576798193185982277202863421407510507355590123588 10857686351772104624161709379450714725955950481357770947 2543733955534725064013357396449336561312357354251991 pr2543733955534725064013357396449336561312357354251991 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr1094932475022233660729101598101867675776290234157552533689 : Nat.Prime 1094932475022233660729101598101867675776290234157552533689 :=
  Hex.ECPP.compact_sound 1094932475022233660729101598101867675776290234157552533689 0 672217832244390689922288980505267101291345665362178416886 44243082869717954436217835955122709835094570242927619015 28075191667236760531515425594019603589210950448066342093 pr28075191667236760531515425594019603589210950448066342093 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr22983925765969685796657163613145601130932899759644112276441310567 : Nat.Prime 22983925765969685796657163613145601130932899759644112276441310567 :=
  Hex.ECPP.compact_sound 22983925765969685796657163613145601130932899759644112276441310567 0 19258233571092704364880055945177599229007920378083311069289583166 21765853779118054503745555713758468504801237203852554106053660430 1094932475022233660729101598101867675776290234157552533689 pr1094932475022233660729101598101867675776290234157552533689 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr2953588623218851586877079279361799903769401019509328442816368532486038228759 : Nat.Prime 2953588623218851586877079279361799903769401019509328442816368532486038228759 :=
  Hex.ECPP.compact_sound 2953588623218851586877079279361799903769401019509328442816368532486038228759 0 2287797444778906758623644249859295487303694596363386514071039633570568954843 2459269098097959149645432592187201995347126750875636154903567139551850710827 22983925765969685796657163613145601130932899759644112276441310567 pr22983925765969685796657163613145601130932899759644112276441310567 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5243706458050241391175292080227785549631481313257535143712350069548464691473502449593 : Nat.Prime 5243706458050241391175292080227785549631481313257535143712350069548464691473502449593 :=
  Hex.ECPP.compact_sound 5243706458050241391175292080227785549631481313257535143712350069548464691473502449593 0 798983319758489633186017514522412488278932096629991039349842165449655917107269926024 1619897900519141652082970308620942190032737898937130751772910607165219004779805787719 2953588623218851586877079279361799903769401019509328442816368532486038228759 pr2953588623218851586877079279361799903769401019509328442816368532486038228759 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr104874129161004827823505841604555710992629641511334072189580072814877821372621250639433 : Nat.Prime 104874129161004827823505841604555710992629641511334072189580072814877821372621250639433 :=
  Hex.ECPP.compact_sound 104874129161004827823505841604555710992629641511334072189580072814877821372621250639433 30845515217709258707895923538970779143504623964137323347625816006591180653184446056165 16413403672231882462996422787329778178099875219943309322825338415938853432684412044668 11574853448388409258629987476539892293833855434352992875162536751267507026162081113111 5243706458050241391175292080227785549631481313257535143712350069548464691473502449593 pr5243706458050241391175292080227785549631481313257535143712350069548464691473502449593 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr33338646667250146726469918999355424078869021991197689690463660474326580516996676150086673721 : Nat.Prime 33338646667250146726469918999355424078869021991197689690463660474326580516996676150086673721 :=
  Hex.ECPP.compact_sound 33338646667250146726469918999355424078869021991197689690463660474326580516996676150086673721 31937934340112116360513024335997819376467273776483124988048494699130910735220357222857166020 29713919428894200218075922958631212875993149425145676900971303494879308274697596605135627018 10643524789471770724207145245617575762219895162434883536775947899819741043531694813006891971 104874129161004827823505841604555710992629641511334072189580072814877821372621250639433 pr104874129161004827823505841604555710992629641511334072189580072814877821372621250639433 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr294061099207273209940116888229727565141706451034748679310584185743571352655472686889216228308868601 : Nat.Prime 294061099207273209940116888229727565141706451034748679310584185743571352655472686889216228308868601 :=
  Hex.ECPP.compact_sound 294061099207273209940116888229727565141706451034748679310584185743571352655472686889216228308868601 58503163608754757202316583119844365301640144560660099201970342694015907136212019776593254983941322 94210008337483848506957766796441116857334471323953652700071910638567309096447360278070538943066466 53039384785512406890119296141125411013685219410605773842217712673870283937643323234229138792786177 33338646667250146726469918999355424078869021991197689690463660474326580516996676150086673721 pr33338646667250146726469918999355424078869021991197689690463660474326580516996676150086673721 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr1054996263331886762306887025234235941513503331782383570250418315243606366404922673822798294953552327515724784617 : Nat.Prime 1054996263331886762306887025234235941513503331782383570250418315243606366404922673822798294953552327515724784617 :=
  Hex.ECPP.compact_sound 1054996263331886762306887025234235941513503331782383570250418315243606366404922673822798294953552327515724784617 313445233823836415961433160211547564873618600304822092918807837216972759271975520439122447749888198506652172245 573119741801170691181798321427514878129015023156242550884906029889327321711578957561473182726767920596517091064 654288834577865063164716214793563968619329327927135548610720427370047892003146802813364461782742691039653744519 294061099207273209940116888229727565141706451034748679310584185743571352655472686889216228308868601 pr294061099207273209940116888229727565141706451034748679310584185743571352655472686889216228308868601 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr3164988789995660286920661075702707824540509995347150710802440021290930042981317991635632012608684057669131233917 : Nat.Prime 3164988789995660286920661075702707824540509995347150710802440021290930042981317991635632012608684057669131233917 :=
  Hex.ECPP.compact_sound 3164988789995660286920661075702707824540509995347150710802440021290930042981317991635632012608684057669131233917 1290983099184467436791672198553085907578050311034126100446484580012507247646512728966386333983007378213884319468 2073300952915513773433565127805575063405741002549259978230178276143998741758919834394587527000862266617284131087 1150249926189751765469486775077843887965513090845404245877032477268508448967474852045099062913099146744956282239 1054996263331886762306887025234235941513503331782383570250418315243606366404922673822798294953552327515724784617 pr1054996263331886762306887025234235941513503331782383570250418315243606366404922673822798294953552327515724784617 (by decide +kernel)

private theorem mf44 : Nat.minFac 278490841076279407188741439481565179355926725853710201632331620642982062389901741890579963524423782637435949041666525000702723914662388812510545494307250950777886431051612811386531 = 87991098722552272708281251793312351581099392851768893748012603709343 := by
  apply least_from_factors (xs:=[3164988789995660286920661075702707824540509995347150710802440021290930042981317991635632012608684057669131233917]) pr87991098722552272708281251793312351581099392851768893748012603709343 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact ⟨pr3164988789995660286920661075702707824540509995347150710802440021290930042981317991635632012608684057669131233917,by decide⟩
private theorem pair44 : b 44 = 24504715090469516941432904999601319785251973260660273967043724756567048602028051553173574023749046960693287568736532682747787451135155298304872484198162793335542125654065474125493611939747139584324518617573961638686345516017674266120530904945349790 ∧ a 44 = 87991098722552272708281251793312351581099392851768893748012603709343 :=
  next_pair pair43.1 mf44

set_option maxRecDepth 250000 in
private theorem mf45 : Nat.minFac 24504715090469516941432904999601319785251973260660273967043724756567048602028051553173574023749046960693287568736532682747787451135155298304872484198162793335542125654065474125493611939747139584324518617573961638686345516017674266120530904945349791 = 107 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair45 : b 45 = 2622004514680238312733320834957341217021961138890649314473678548952674200417001516189572420541148024794181769854808997054013257271461616918621355809203418886903007444985005731427816477552943935522723492080413895339438970213891146474896806829152427530 ∧ a 45 = 107 :=
  next_pair pair44.1 mf45

set_option maxRecDepth 250000 in
private theorem mf46 : Nat.minFac 2622004514680238312733320834957341217021961138890649314473678548952674200417001516189572420541148024794181769854808997054013257271461616918621355809203418886903007444985005731427816477552943935522723492080413895339438970213891146474896806829152427531 = 127 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair46 : b 46 = 332994573364390265717131746039582334561789064639112462938157175716989623452959192556075697408725799148861084771560742625859683673475625348664912187768834198636681945513095727891332692649223879811385883494212564708108749217164175602311894467302358296310 ∧ a 46 = 127 :=
  next_pair pair45.1 mf46

set_option maxRecDepth 250000 in
private theorem mf47 : Nat.minFac 332994573364390265717131746039582334561789064639112462938157175716989623452959192556075697408725799148861084771560742625859683673475625348664912187768834198636681945513095727891332692649223879811385883494212564708108749217164175602311894467302358296311 = 3313 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair47 : b 47 = 1103211021556224950320857474629136274403207171149379589714114723150386622499653804938278785515108572580176773848180740319473132010224746780126854078078147700083327285484886146503985210746878713815121432016326226877964286156464913770459306370172713035675030 ∧ a 47 = 3313 :=
  next_pair pair46.1 mf47

private theorem pr1609 : Nat.Prime 1609 := by norm_num1

private theorem pr2113 : Nat.Prime 2113 := by norm_num1

private theorem pr19997 : Nat.Prime 19997 := by norm_num1

private theorem pr5302918962823 : Nat.Prime 5302918962823 := by
  apply PartialOrderPrime.sound (b:=5) (L:=[(2, 1), (3, 1), (13, 1), (1609, 1), (2113, 1), (19997, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr13
  · exact pr1609
  · exact pr2113
  · exact pr19997

private theorem pr6013510103841283 : Nat.Prime 6013510103841283 := by
  apply PartialOrderPrime.sound (b:=2) (L:=[(2, 1), (3, 4), (7, 1), (5302918962823, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr7
  · exact pr5302918962823

set_option maxRecDepth 12000 in
private theorem pr692107757498630484556428356947 : Nat.Prime 692107757498630484556428356947 :=
  Hex.ECPP.compact_sound 692107757498630484556428356947 0 409240841172417346749916415157 146393663451142129782053049966 6013510103841283 pr6013510103841283 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr3377536453361785397177044994053281244024771219 : Nat.Prime 3377536453361785397177044994053281244024771219 :=
  Hex.ECPP.compact_sound 3377536453361785397177044994053281244024771219 0 738883377842954436890710776845722888936878574 1571439798999601298145599557277007869699191466 692107757498630484556428356947 pr692107757498630484556428356947 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr124398045113767917963427755124116418535737700774503 : Nat.Prime 124398045113767917963427755124116418535737700774503 :=
  Hex.ECPP.compact_sound 124398045113767917963427755124116418535737700774503 0 81143990522218222554730720831655196554212827007124 52362252290329745558199843390774183129256944497828 3377536453361785397177044994053281244024771219 pr3377536453361785397177044994053281244024771219 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr403973072857487553456548450802145892790538582806441458569 : Nat.Prime 403973072857487553456548450802145892790538582806441458569 :=
  Hex.ECPP.compact_sound 403973072857487553456548450802145892790538582806441458569 0 353946930260056253297265797072635418225626215716065192982 101604811180999433365171179919367656239399744733700504942 124398045113767917963427755124116418535737700774503 pr124398045113767917963427755124116418535737700774503 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr1469432661811613816295629075467233677672244787584380643359861671 : Nat.Prime 1469432661811613816295629075467233677672244787584380643359861671 :=
  Hex.ECPP.compact_sound 1469432661811613816295629075467233677672244787584380643359861671 0 1205681651263736750895271561331439975543654360616623499357829520 837145771478341811870095383461506006121547150970161037545290858 403973072857487553456548450802145892790538582806441458569 pr403973072857487553456548450802145892790538582806441458569 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr227432689108589532754984915075774848386671439568260420754414940780761245893 : Nat.Prime 227432689108589532754984915075774848386671439568260420754414940780761245893 :=
  Hex.ECPP.compact_sound 227432689108589532754984915075774848386671439568260420754414940780761245893 0 179080943419241994027391404367819460294959303986710739873221050950831247496 79373393645840748582584043398167273122413404822599247519992521492382312231 1469432661811613816295629075467233677672244787584380643359861671 pr1469432661811613816295629075467233677672244787584380643359861671 (by decide +kernel)

private theorem pr419 : Nat.Prime 419 := by norm_num1

private theorem pr138959 : Nat.Prime 138959 := by
  apply PartialOrderPrime.sound (b:=7) (L:=[(2, 1), (17, 1), (61, 1), (67, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr17
  · exact pr61
  · exact pr67

private theorem pr4931 : Nat.Prime 4931 := by norm_num1

private theorem pr41 : Nat.Prime 41 := by norm_num1

private theorem pr3041 : Nat.Prime 3041 := by norm_num1

private theorem pr334511 : Nat.Prime 334511 := by
  apply PartialOrderPrime.sound (b:=13) (L:=[(2, 1), (5, 1), (11, 1), (3041, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr5
  · exact pr11
  · exact pr3041

private theorem pr30951215669251 : Nat.Prime 30951215669251 := by
  apply PartialOrderPrime.sound (b:=3) (L:=[(2, 1), (3, 2), (5, 3), (17, 1), (41, 1), (59, 1), (334511, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr17
  · exact pr41
  · exact pr59
  · exact pr334511

private theorem pr10988672001485521033 : Nat.Prime 10988672001485521033 := by
  apply PartialOrderPrime.sound (b:=7) (L:=[(2, 3), (3, 2), (4931, 1), (30951215669251, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr4931
  · exact pr30951215669251

private theorem pr19194074149266141321513812791 : Nat.Prime 19194074149266141321513812791 := by
  apply PartialOrderPrime.sound (b:=6) (L:=[(2, 1), (3, 1), (5, 1), (419, 1), (138959, 1), (10988672001485521033, 1)]) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2
  · exact pr3
  · exact pr5
  · exact pr419
  · exact pr138959
  · exact pr10988672001485521033

set_option maxRecDepth 12000 in
private theorem pr1498692292514033938705353606476610811 : Nat.Prime 1498692292514033938705353606476610811 :=
  Hex.ECPP.compact_sound 1498692292514033938705353606476610811 0 509648969877977270399484665193437668 1335836184465398056492594913110747258 19194074149266141321513812791 pr19194074149266141321513812791 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr58448999408047323620585535819945558901 : Nat.Prime 58448999408047323620585535819945558901 :=
  Hex.ECPP.compact_sound 58448999408047323620585535819945558901 0 21963334674211068809540503743566562862 15272652083688124954881443709456167914 1498692292514033938705353606476610811 pr1498692292514033938705353606476610811 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr188556238294363033810720577042057017737276373 : Nat.Prime 188556238294363033810720577042057017737276373 :=
  Hex.ECPP.compact_sound 188556238294363033810720577042057017737276373 0 36525403877399425399219072125168630895894238 92618581481408234460920811297141622615484466 58448999408047323620585535819945558901 pr58448999408047323620585535819945558901 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr34519910843164265801457724875094564803108090752235725154383431 : Nat.Prime 34519910843164265801457724875094564803108090752235725154383431 :=
  Hex.ECPP.compact_sound 34519910843164265801457724875094564803108090752235725154383431 0 32564961706679460902700497727370346528325161175024121508783736 24624161727705302688326638652835035085784540499534234220352198 188556238294363033810720577042057017737276373 pr188556238294363033810720577042057017737276373 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr83187600025934346956048089543897374898345677098746244847901786250653 : Nat.Prime 83187600025934346956048089543897374898345677098746244847901786250653 :=
  Hex.ECPP.compact_sound 83187600025934346956048089543897374898345677098746244847901786250653 0 55915700945574898414288482073275705471330887982751944370346883146107 28424179272440410875614493149554541251222692526330406526737222601402 34519910843164265801457724875094564803108090752235725154383431 pr34519910843164265801457724875094564803108090752235725154383431 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr138053218376809107543276285261353323253436868956833352356580556712853228346261 : Nat.Prime 138053218376809107543276285261353323253436868956833352356580556712853228346261 :=
  Hex.ECPP.compact_sound 138053218376809107543276285261353323253436868956833352356580556712853228346261 0 14868737620246034356354411645038340446185504248604661649574857465542105037152 103437738217887560950938848759317908181162591585082338371400979169734353793531 83187600025934346956048089543897374898345677098746244847901786250653 pr83187600025934346956048089543897374898345677098746244847901786250653 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr234690471240575482823569684944300649530860655931596082202788321821463968420229949 : Nat.Prime 234690471240575482823569684944300649530860655931596082202788321821463968420229949 :=
  Hex.ECPP.compact_sound 234690471240575482823569684944300649530860655931596082202788321821463968420229949 1 37432134045617688200385445637772053917999749261603064781826699806906877623163187 28351939534350417600254052471254637728937083807748572325419586124921845187221234 138053218376809107543276285261353323253436868956833352356580556712853228346261 pr138053218376809107543276285261353323253436868956833352356580556712853228346261 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr30509761261274812767064059042759084439011982708712937355612506998172178639838432297 : Nat.Prime 30509761261274812767064059042759084439011982708712937355612506998172178639838432297 :=
  Hex.ECPP.compact_sound 30509761261274812767064059042759084439011982708712937355612506998172178639838432297 23802727587981239817299660478515563194329526477072892348537511455747592297428328992 1071025377812962156766361409414738534885161480350166384940018524819301117710315633 15402315320019001225557337784469883094438985068859522220094703733873137127118471754 234690471240575482823569684944300649530860655931596082202788321821463968420229949 pr234690471240575482823569684944300649530860655931596082202788321821463968420229949 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr244078090090198502136512472342072675512096628113981051561654615531817896646189782539 : Nat.Prime 244078090090198502136512472342072675512096628113981051561654615531817896646189782539 :=
  Hex.ECPP.compact_sound 244078090090198502136512472342072675512096628113981051561654615531817896646189782539 137038574425603189765917248831126456110262531904923990532190121932865125017576847589 196705682985112646125363814251878944721050089554482648635270483820678313676318995228 238581608828591436771613876361737384024992497861363975254570219341151316448205373949 30509761261274812767064059042759084439011982708712937355612506998172178639838432297 pr30509761261274812767064059042759084439011982708712937355612506998172178639838432297 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr16450877447158539122369150715954042067728015775393122187959999909612524717533883752810878858223 : Nat.Prime 16450877447158539122369150715954042067728015775393122187959999909612524717533883752810878858223 :=
  Hex.ECPP.compact_sound 16450877447158539122369150715954042067728015775393122187959999909612524717533883752810878858223 0 13357769895221979284084102390698132461483059750639239746001339287112441322999075235204097800037 4221741140556703841814916141524304555646927871342024627235130948758408971415562185413516555461 244078090090198502136512472342072675512096628113981051561654615531817896646189782539 pr244078090090198502136512472342072675512096628113981051561654615531817896646189782539 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr75131157301173048171859911319762110123313848046212951851001074338339836097646593873912075823068141 : Nat.Prime 75131157301173048171859911319762110123313848046212951851001074338339836097646593873912075823068141 :=
  Hex.ECPP.compact_sound 75131157301173048171859911319762110123313848046212951851001074338339836097646593873912075823068141 0 72217510678382472077389640216941547385906096960890408562032860036171618245910095148807720251720289 42094436331514715995672581307114689777315153877571405351223773642770056528811950853648104632315836 16450877447158539122369150715954042067728015775393122187959999909612524717533883752810878858223 pr16450877447158539122369150715954042067728015775393122187959999909612524717533883752810878858223 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr67344665735804144645289478465182069348506487555025999546424691394414949562936922410763080861718548145009181 : Nat.Prime 67344665735804144645289478465182069348506487555025999546424691394414949562936922410763080861718548145009181 :=
  Hex.ECPP.compact_sound 67344665735804144645289478465182069348506487555025999546424691394414949562936922410763080861718548145009181 67344665735804144645289478465182069348506487555025999546424691394414949562936922410763080861718548145009180 51912976354724162418991951602081394775669557982814311359150306156020071153244160023076456002461581396616527 23077974989144669937307422979964268084329474470825164004671852109963226704158479229470058960898606470811060 75131157301173048171859911319762110123313848046212951851001074338339836097646593873912075823068141 pr75131157301173048171859911319762110123313848046212951851001074338339836097646593873912075823068141 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5118122537128777682607229903611879525672290152240292087708609503809682182190149563911647685525521890939998722085279 : Nat.Prime 5118122537128777682607229903611879525672290152240292087708609503809682182190149563911647685525521890939998722085279 :=
  Hex.ECPP.compact_sound 5118122537128777682607229903611879525672290152240292087708609503809682182190149563911647685525521890939998722085279 21234640619031340045020572876500655614550972788938203890046051778907141300304915899253247522324695671013522921586 1404537244680081391797576535477249755994965275864620760009581439486118763188806606284393896424694612707710541888348 4353656262360473931979372625121848236839810450496844831985695491938105271352600555049709379176171192021984251371970 67344665735804144645289478465182069348506487555025999546424691394414949562936922410763080861718548145009181 pr67344665735804144645289478465182069348506487555025999546424691394414949562936922410763080861718548145009181 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr491339763564362657530294070746740434464539854615068040420042016672135845658957054700559220517826395377000453338900479 : Nat.Prime 491339763564362657530294070746740434464539854615068040420042016672135845658957054700559220517826395377000453338900479 :=
  Hex.ECPP.compact_sound 491339763564362657530294070746740434464539854615068040420042016672135845658957054700559220517826395377000453338900479 125160786908479415524000234488443386537190614507939097412306417963401923103059222303487843232971312285142934060962912 317552521017183345512545123344784885430294529727720132254892530565664242451119090271373068629332555187475467221452087 307974278765328487367446892332103131853888211995264356641982711547678264909555644953434129793913492684244245335692663 5118122537128777682607229903611879525672290152240292087708609503809682182190149563911647685525521890939998722085279 pr5118122537128777682607229903611879525672290152240292087708609503809682182190149563911647685525521890939998722085279 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr17688231488317055671090586546882655640723434766142449455121681270120265134529531629399691581140975220824981428309845171 : Nat.Prime 17688231488317055671090586546882655640723434766142449455121681270120265134529531629399691581140975220824981428309845171 :=
  Hex.ECPP.compact_sound 17688231488317055671090586546882655640723434766142449455121681270120265134529531629399691581140975220824981428309845171 14947656964982379015431989820927386024160408847173868542830929165232521603834416927957181453139826941365529959878354974 16979054757542733548553229591358908862541945610056080293709537882888269820623316656613158279103481536778747613152870181 7114225811232241532540161228734400693593956754148070658970827908074460357758533470290887163628490652658061806501450223 491339763564362657530294070746740434464539854615068040420042016672135845658957054700559220517826395377000453338900479 pr491339763564362657530294070746740434464539854615068040420042016672135845658957054700559220517826395377000453338900479 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr415478869429079320658246787399726698344952759221919995251353187910735749141135362150282455621903823772525298850025472502093 : Nat.Prime 415478869429079320658246787399726698344952759221919995251353187910735749141135362150282455621903823772525298850025472502093 :=
  Hex.ECPP.compact_sound 415478869429079320658246787399726698344952759221919995251353187910735749141135362150282455621903823772525298850025472502093 65001711982057095168000 69440913381214463449858068004075298118296359054837416808652147932215622869220751197594186961962180914002142505328329834713 280717776867503545433780299331162377601445673039445372194430080846181552655785243761373840395844893984047838789194280254195 17688231488317055671090586546882655640723434766142449455121681270120265134529531629399691581140975220824981428309845171 pr17688231488317055671090586546882655640723434766142449455121681270120265134529531629399691581140975220824981428309845171 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr149987871863897634757627090251301338102527946079113118285738501533243660340005046523553327483820248570964511497218683553453451 : Nat.Prime 149987871863897634757627090251301338102527946079113118285738501533243660340005046523553327483820248570964511497218683553453451 :=
  Hex.ECPP.compact_sound 149987871863897634757627090251301338102527946079113118285738501533243660340005046523553327483820248570964511497218683553453451 149987871863897634757627090251301338102527946079113118285738501533243660340005046523553327483820248570899509785236626458285451 60756734534554394082059827822098882020295151502524022977063673365773937715401207696082812517466333042962182247168432232460727 145521689204991343630908264591001439580297371733693391157314039713317835148377625353824239514186048861190573380966392227640356 415478869429079320658246787399726698344952759221919995251353187910735749141135362150282455621903823772525298850025472502093 pr415478869429079320658246787399726698344952759221919995251353187910735749141135362150282455621903823772525298850025472502093 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr119463278056319953083664964285551831159168613600338849146553642424051807171088633472120631750681650111521718666511616395244300592769561 : Nat.Prime 119463278056319953083664964285551831159168613600338849146553642424051807171088633472120631750681650111521718666511616395244300592769561 :=
  Hex.ECPP.compact_sound 119463278056319953083664964285551831159168613600338849146553642424051807171088633472120631750681650111521718666511616395244300592769561 89961526066528601948825516261848134283813800016306216774229202135538149141693359106830204585610783598279235927685214198874501503491999 10937486020096155789380989314553548800725025045085095075307118222621202839738022632803196832399559499140191653280058054170795343327430 77082617711183910581664011006921939599179930257506423610181736026545834787840597483094557395123526097501627567022063017612902646569227 149987871863897634757627090251301338102527946079113118285738501533243660340005046523553327483820248570964511497218683553453451 pr149987871863897634757627090251301338102527946079113118285738501533243660340005046523553327483820248570964511497218683553453451 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr7406723239491837091187227785704213531868454043221008647086325830291382378055250160176564982599943317757727984275128138620197479314167297 : Nat.Prime 7406723239491837091187227785704213531868454043221008647086325830291382378055250160176564982599943317757727984275128138620197479314167297 :=
  Hex.ECPP.compact_sound 7406723239491837091187227785704213531868454043221008647086325830291382378055250160176564982599943317757727984275128138620197479314167297 3783804006769422976252419306028765267129513009208244131261064807828364259445850261187111169547943346890738981601317551164499327005580987 1935957707065895285305845304064441852707543061699705590499540182329820931344483332390387514409985088640491947902455987056765380281073135 5191861656288259038360199119001938645887320092757759444125898992255931209130743112749650721587961325893606353854559079631282677316925373 119463278056319953083664964285551831159168613600338849146553642424051807171088633472120631750681650111521718666511616395244300592769561 pr119463278056319953083664964285551831159168613600338849146553642424051807171088633472120631750681650111521718666511616395244300592769561 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr607292051852414706780623180605459875904958283911776940991902027477251053139479040304951614568114826719198091619824523580085145767922837065461 : Nat.Prime 607292051852414706780623180605459875904958283911776940991902027477251053139479040304951614568114826719198091619824523580085145767922837065461 :=
  Hex.ECPP.compact_sound 607292051852414706780623180605459875904958283911776940991902027477251053139479040304951614568114826719198091619824523580085145767922837065461 607292051852414706780623180605459875904958283911776940991902027477251053139479040304951614568114826719198091619824523580085145767922837065460 414464555157198139330978980148305286063896956868696741237485019489011340325447862506896844744769230556469141798755018325607933924586875048625 381313051977549081297318100974296000832523664881134683669548836135088827632965181729525450095878069645951242966811476815717091245371895413338 7406723239491837091187227785704213531868454043221008647086325830291382378055250160176564982599943317757727984275128138620197479314167297 pr7406723239491837091187227785704213531868454043221008647086325830291382378055250160176564982599943317757727984275128138620197479314167297 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr18826053607424855910199318598769256153053706801265085170748962851794782870256984729595151476996935469539921567500239092501224163873591416524633 : Nat.Prime 18826053607424855910199318598769256153053706801265085170748962851794782870256984729595151476996935469539921567500239092501224163873591416524633 :=
  Hex.ECPP.compact_sound 18826053607424855910199318598769256153053706801265085170748962851794782870256984729595151476996935469539921567500239092501224163873591416524633 17490913371053206769235390860792046612826657749524835850010045109669923811629107657363999195295038080754281753052952019635203222019460063962863 13099874610431782657157482853885117986885726285189690408659240887276403314739016562488713368348998533320722449608457258999257494096062288862801 8170952869714670412546254385605188673845110736687222784615532705522028262625135606295207971203817015140975335878981154544280732589940367838187 607292051852414706780623180605459875904958283911776940991902027477251053139479040304951614568114826719198091619824523580085145767922837065461 pr607292051852414706780623180605459875904958283911776940991902027477251053139479040304951614568114826719198091619824523580085145767922837065461 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr112802851655541408035815966747398369942162546989746598050181831565600866150960458664017853451593538256917683618127770946853257605789101823466251382541 : Nat.Prime 112802851655541408035815966747398369942162546989746598050181831565600866150960458664017853451593538256917683618127770946853257605789101823466251382541 :=
  Hex.ECPP.compact_sound 112802851655541408035815966747398369942162546989746598050181831565600866150960458664017853451593538256917683618127770946853257605789101823466251382541 112802851655541408035815966747398369942162546989746598050181831565600866150960458664017853451593538256917683618127770946853257605789101823466251382540 29025357685601063762609866130033985487042927152891928377921089495506716624967909980203708655175117800460255252739888121279675661402968956980644355769 72171214018612863979297322303870416496730576427180266236923825087775035126300079268901708715212829752270796563787558772836913152788365046253139234034 18826053607424855910199318598769256153053706801265085170748962851794782870256984729595151476996935469539921567500239092501224163873591416524633 pr18826053607424855910199318598769256153053706801265085170748962851794782870256984729595151476996935469539921567500239092501224163873591416524633 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr5786109472819340983789144198341051987813285685292062000386026868325930828347214703903280594057688843458550520441045907524348454251419599326700501948405749 : Nat.Prime 5786109472819340983789144198341051987813285685292062000386026868325930828347214703903280594057688843458550520441045907524348454251419599326700501948405749 :=
  Hex.ECPP.compact_sound 5786109472819340983789144198341051987813285685292062000386026868325930828347214703903280594057688843458550520441045907524348454251419599326700501948405749 4291574909828791248797667023869409617904210702956651121506311373864464525339358914092283492797199385112534233722485937656323045926428733322780597292975888 145344118070614220979572894855478265477822642482279525939769587916794952469394378958459275820229077839881283285199556111129425653624745555241125922750919 4945799494288411466367257915991293957305120078396108749210249981705533573853926412613313609516494545372536870315030258575171687154260910613095346544359838 112802851655541408035815966747398369942162546989746598050181831565600866150960458664017853451593538256917683618127770946853257605789101823466251382541 pr112802851655541408035815966747398369942162546989746598050181831565600866150960458664017853451593538256917683618127770946853257605789101823466251382541 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr1902661398687375334708578203358827018523603095184227765779890217237366008401845003093383642643001265834751781501663418651521229179282538372662051038895725081565009 : Nat.Prime 1902661398687375334708578203358827018523603095184227765779890217237366008401845003093383642643001265834751781501663418651521229179282538372662051038895725081565009 :=
  Hex.ECPP.compact_sound 1902661398687375334708578203358827018523603095184227765779890217237366008401845003093383642643001265834751781501663418651521229179282538372662051038895725081565009 1546754060138588259527091327844122179911832553930936006676980343119516866214197993285062846165633350876999898695155284988109540970608799359661469375809064709421502 174854118819494687434896550247373779403754902740458645451632333047520223853613222785453139552105929106703826902991246225774140800856801105036320939442613029910715 1611700202306108762311425120767273684786916866427704106665558894416512145688116152829637285972099709547043070739631933794126010716051312257429459734635470633258661 5786109472819340983789144198341051987813285685292062000386026868325930828347214703903280594057688843458550520441045907524348454251419599326700501948405749 pr5786109472819340983789144198341051987813285685292062000386026868325930828347214703903280594057688843458550520441045907524348454251419599326700501948405749 (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem pr4850714406447914527347493347887006780765353433979065623675486187490387777411140183141044936823311325371603159045427508919677245335424955781302624439588917360053192836163350828151467 : Nat.Prime 4850714406447914527347493347887006780765353433979065623675486187490387777411140183141044936823311325371603159045427508919677245335424955781302624439588917360053192836163350828151467 :=
  Hex.ECPP.compact_sound 4850714406447914527347493347887006780765353433979065623675486187490387777411140183141044936823311325371603159045427508919677245335424955781302624439588917360053192836163350828151467 4850714406447914527347493347887006780765353433979065623675486187490387777411140183141044936823311325371603159045427508919677245335424955781302624439588917360053192836160997968310955 640311277555992597999993821904904061951422964760246016279965845632279189648773836729401004879861317550040229624544546686775722080532868240785493171991845558332541320686741910009469 510818520112351046545789036228637539780107057342352671054720060106978961902720179823818817353595037931582455016154451240049812590612058545633889567716705418721447484310608078141142 1902661398687375334708578203358827018523603095184227765779890217237366008401845003093383642643001265834751781501663418651521229179282538372662051038895725081565009 pr1902661398687375334708578203358827018523603095184227765779890217237366008401845003093383642643001265834751781501663418651521229179282538372662051038895725081565009 (by decide +kernel)

private theorem mf48 : Nat.minFac 1103211021556224950320857474629136274403207171149379589714114723150386622499653804938278785515108572580176773848180740319473132010224746780126854078078147700083327285484886146503985210746878713815121432016326226877964286156464913770459306370172713035675031 = 227432689108589532754984915075774848386671439568260420754414940780761245893 := by
  apply least_from_factors (xs:=[4850714406447914527347493347887006780765353433979065623675486187490387777411140183141044936823311325371603159045427508919677245335424955781302624439588917360053192836163350828151467]) pr227432689108589532754984915075774848386671439568260420754414940780761245893 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  subst q
  exact ⟨pr4850714406447914527347493347887006780765353433979065623675486187490387777411140183141044936823311325371603159045427508919677245335424955781302624439588917360053192836163350828151467,by decide⟩
private theorem pair48 : b 48 = 250906249286766374501304086703004213379442724887334780046679376688371110514753668691552606105533034459147338274446761436697524149978698927795306942226663660324221756259438316167116332029649331524306430636738431832879587214759303659591938461898659431750901007885157280356065132603370895833133368320422886191234500273798579070151790 ∧ a 48 = 227432689108589532754984915075774848386671439568260420754414940780761245893 :=
  next_pair pair47.1 mf48

set_option maxRecDepth 250000 in
private theorem mf49 : Nat.minFac 250906249286766374501304086703004213379442724887334780046679376688371110514753668691552606105533034459147338274446761436697524149978698927795306942226663660324221756259438316167116332029649331524306430636738431832879587214759303659591938461898659431750901007885157280356065132603370895833133368320422886191234500273798579070151791 = 59 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair49 : b 49 = 14803468707919216095576941115477248589387120768352752022754083224613895520370466452801603760226449033089692958192358924765153924848743236739923109591373155959129083619306860653859863589749310559934079407567567478139895645670798915915924369252020906473303159465224279541007842823598882854154868730904950285282835516154116165138955610 ∧ a 49 = 59 :=
  next_pair pair48.1 mf49

set_option maxRecDepth 250000 in
private theorem mf50 : Nat.minFac 14803468707919216095576941115477248589387120768352752022754083224613895520370466452801603760226449033089692958192358924765153924848743236739923109591373155959129083619306860653859863589749310559934079407567567478139895645670798915915924369252020906473303159465224279541007842823598882854154868730904950285282835516154116165138955611 = 31 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair50 : b 50 = 458907529945495698962885174579794706271000743818935312705376579963030761131484460036849716567019920025780481703963126667719771670311040338937616397332567834733001592198512680269655771282228627357956461634594591822336765015794766393393655446812648100672397943421952665771243127531565368478800930658053458843767901000777601119307623910 ∧ a 50 = 31 :=
  next_pair pair49.1 mf50

set_option maxRecDepth 250000 in
private theorem mf51 : Nat.minFac 458907529945495698962885174579794706271000743818935312705376579963030761131484460036849716567019920025780481703963126667719771670311040338937616397332567834733001592198512680269655771282228627357956461634594591822336765015794766393393655446812648100672397943421952665771243127531565368478800930658053458843767901000777601119307623911 = 211 :=
  least_from_scan (by decide) (by decide) (by decide) (by decide +kernel)
private theorem pair51 : b 51 = 96829488818499592481168771836336683023181156945795350980834458372199490598743221067775290195641203125439681639536219726888871822435629511515837059837171813128663335953886175536897367740550240372528813404899458874513057418332695709006061299277468749241875966062032012477732299909160292749026996368849279816035027111164073836173908645010 ∧ a 51 = 211 :=
  next_pair pair50.1 mf51

private theorem enumerated (f : ℕ → ℕ) : (List.range' 1 51).map f = [f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24, f 25, f 26, f 27, f 28, f 29, f 30, f 31, f 32, f 33, f 34, f 35, f 36, f 37, f 38, f 39, f 40, f 41, f 42, f 43, f 44, f 45, f 46, f 47, f 48, f 49, f 50, f 51] := by rfl

theorem published_prefix  : (List.range' 1 51).map a = [2, 3, 7, 43, 13, 53, 5, 6221671, 38709183810571, 139, 2801, 11, 17, 5471, 52662739, 23003, 30693651606209, 37, 1741, 1313797957, 887, 71, 7127, 109, 23, 97, 159227, 643679794963466223081509857, 103, 1079990819, 9539, 3143065813, 29, 3847, 89, 19, 577, 223, 139703, 457, 9649, 61, 4357, 87991098722552272708281251793312351581099392851768893748012603709343, 107, 127, 3313, 227432689108589532754984915075774848386671439568260420754414940780761245893, 59, 31, 211] :=
  (enumerated a).trans (congrArg₂ List.cons pair1.2 (congrArg₂ List.cons pair2.2 (congrArg₂ List.cons pair3.2 (congrArg₂ List.cons pair4.2 (congrArg₂ List.cons pair5.2 (congrArg₂ List.cons pair6.2 (congrArg₂ List.cons pair7.2 (congrArg₂ List.cons pair8.2 (congrArg₂ List.cons pair9.2 (congrArg₂ List.cons pair10.2 (congrArg₂ List.cons pair11.2 (congrArg₂ List.cons pair12.2 (congrArg₂ List.cons pair13.2 (congrArg₂ List.cons pair14.2 (congrArg₂ List.cons pair15.2 (congrArg₂ List.cons pair16.2 (congrArg₂ List.cons pair17.2 (congrArg₂ List.cons pair18.2 (congrArg₂ List.cons pair19.2 (congrArg₂ List.cons pair20.2 (congrArg₂ List.cons pair21.2 (congrArg₂ List.cons pair22.2 (congrArg₂ List.cons pair23.2 (congrArg₂ List.cons pair24.2 (congrArg₂ List.cons pair25.2 (congrArg₂ List.cons pair26.2 (congrArg₂ List.cons pair27.2 (congrArg₂ List.cons pair28.2 (congrArg₂ List.cons pair29.2 (congrArg₂ List.cons pair30.2 (congrArg₂ List.cons pair31.2 (congrArg₂ List.cons pair32.2 (congrArg₂ List.cons pair33.2 (congrArg₂ List.cons pair34.2 (congrArg₂ List.cons pair35.2 (congrArg₂ List.cons pair36.2 (congrArg₂ List.cons pair37.2 (congrArg₂ List.cons pair38.2 (congrArg₂ List.cons pair39.2 (congrArg₂ List.cons pair40.2 (congrArg₂ List.cons pair41.2 (congrArg₂ List.cons pair42.2 (congrArg₂ List.cons pair43.2 (congrArg₂ List.cons pair44.2 (congrArg₂ List.cons pair45.2 (congrArg₂ List.cons pair46.2 (congrArg₂ List.cons pair47.2 (congrArg₂ List.cons pair48.2 (congrArg₂ List.cons pair49.2 (congrArg₂ List.cons pair50.2 (congrArg₂ List.cons pair51.2 (rfl : ([] : List ℕ) = []))))))))))))))))))))))))))))))))))))))))))))))))))))


end MullinPrefix
namespace MullinGate
open OeisA945

def terminal : ℕ := 96829488818499592481168771836336683023181156945795350980834458372199490598743221067775290195641203125439681639536219726888871822435629511515837059837171813128663335953886175536897367740550240372528813404899458874513057418332695709006061299277468749241875966062032012477732299909160292749026996368849279816035027111164073836173908645010

theorem gate (x : ℕ) : (terminal*x+1).minFac = 41 ↔ x%41 = 17 := by
  have hb : terminal ≡ 12 [MOD 41] := by decide +kernel
  have hx : x ≡ x%41 [MOD 41] := (Nat.mod_mod _ _).symm
  have congr := (hb.mul hx).add (Nat.ModEq.refl 1)
  have residue : ∀ u : Fin 41, (12*u.val+1)%41=0 ↔ u.val=17 := by decide +kernel
  have divs : 41 ∣ terminal*x+1 ↔ x%41=17 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change (terminal*x+1)%41=(12*(x%41)+1)%41 at congr
    rw [congr]
    exact residue ⟨x%41,Nat.mod_lt _ (by decide)⟩
  constructor
  · intro h
    apply divs.mp
    rw [←h]
    exact Nat.minFac_dvd _
  · intro h
    have hd := divs.mpr h
    apply le_antisymm (Nat.minFac_le_of_dvd (by decide) hd)
    by_contra! hsmall
    have hp41 : Nat.Prime 41 := by decide
    have qprime := Nat.minFac_prime (by intro e; exact hp41.not_dvd_one (e ▸ hd) : terminal*x+1 ≠ 1)
    have cover : ∀ u : Fin 41, u.val.Prime → u.val ∣ terminal := by decide +kernel
    have dB := cover ⟨_,hsmall⟩ qprime
    exact qprime.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left dB x)).mp (Nat.minFac_dvd _))


private theorem specialize_gate {k B p t : ℕ} (hb : b k = B)
    (hg : ∀ x : ℕ, (B*x+1).minFac=p ↔ x%p=t) :
    a (k+2)=p ↔ a (k+1)%p=t := by
  change (b k*a (k+1)+1).minFac=p ↔ _
  rw [hb]
  exact hg _
private theorem no_hit {k B p : ℕ} (hb : b k = B) (hd : ¬p∣B+1) :
    a (k+1) ≠ p := by
  intro h
  apply hd
  have ad : a (k+1) ∣ b k+1 := Nat.minFac_dvd _
  rw [h,hb] at ad
  exact ad

private theorem reindex {i j i' j' p t : ℕ} (hi : i=i') (hj : j=j')
    (h : a i=p ↔ a j%p=t) : a i'=p ↔ a j'%p=t := hi ▸ hj ▸ h
theorem next_opportunity_raw (h : b 51 = terminal) : a (51+2)=41 ↔ a (51+1)%41=17 :=
  @specialize_gate 51 terminal 41 17 h gate
theorem next_opportunity : a 53=41 ↔ a 52%41=17 :=
  @reindex (51+2) (51+1) 53 52 41 17 rfl rfl (next_opportunity_raw MullinPrefix.pair51.1)
theorem next_not_41_raw (h : b 51 = terminal) : a (51+1) ≠ 41 :=
  @no_hit 51 terminal 41 h (by decide +kernel)
private theorem reindex_ne {i j p : ℕ} (h : i=j) (hne : a i ≠ p) : a j ≠ p := h ▸ hne
theorem next_not_41 : a 52 ≠ 41 :=
  @reindex_ne (51+1) 52 41 rfl (next_not_41_raw MullinPrefix.pair51.1)
end MullinGate

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R2.H1 :=
  MullinPrefix.published_prefix
