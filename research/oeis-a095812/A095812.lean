import Mathlib

/-!
# OEIS A095812: greatest number not divisible by 4 with exactly n partitions into three positive squares

Source: https://oeis.org/A095812
Credit: Sudharsan Rajendiran

A095812(n) is the greatest number, not divisible by 4, having exactly `n` partitions into three
positive squares (offset 1). The entry says that its terms are conjectured values (T. D. Noe, 2004;
the Mathematica program checks numbers up to 10^6, and the b-file by Donovan Johnson is checked up
to 10^8). We state the conjecture for the 34 listed data terms: for each `n = 1, ..., 34` the
listed value `v(n)` is the greatest element of the set of `m` with `4 ∤ m` and exactly `n`
partitions of `m` into three positive squares. In particular this asserts that the set is bounded
above (so the greatest element exists) and that no larger such `m` exists.

Conventions: a partition of `m` into three positive squares is a triple `(x, y, z)` of positive
integers with `x ≤ y ≤ z` and `x^2 + y^2 + z^2 = m`; all entries are at most `m`, so `r m` counts
such triples in `[1, m]^3`. `vals` lists `v(1), ..., v(34)`, and `vals.getD i 0` is `v(i+1)`.
-/

namespace OMA.S_oeis_a095812

/-- The number of partitions of `m` into three positive squares `x^2 + y^2 + z^2`,
`1 ≤ x ≤ y ≤ z`. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)).card

/-- The 34 listed data terms `A095812(1), ..., A095812(34)`. -/
def vals : List ℕ :=
  [793, 1885, 3763, 6307, 13843, 16003, 21547, 34483, 48427, 54763, 85507, 90787, 111763,
    103387, 166147, 137083, 222643, 211843, 289963, 253507, 296587, 319867, 462883, 375523,
    393187, 546067, 502483, 532123, 615883, 590947, 662803, 991027, 703123, 958483]

end OMA.S_oeis_a095812

namespace OMA.R_oeis_a095812_R1
open OMA.S_oeis_a095812
/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ i : ℕ, i < vals.length → ∀ m ∈ {m : ℕ | ¬ 4 ∣ m ∧ r m = i + 1}, m ≤ (vals.getD i 0)

end OMA.R_oeis_a095812_R1



/-!
# Bounded A095812 certificate through 1,809,322

The packed-coefficient certificate below is adapted from @gjm31416,
PR 174294, commit a70ace124e8f32ed7614340c2a161464743f10f2.
The project also has a written global argument by Jinhyeok Yun using squarefree fields
(desk note 1005986, research/three-square-maxima/Maxima.md in their fork,
commit 0928c9f615cd878ce412d5e01277f257844dd1fa). The arithmetic reduction here
uses order discriminants directly. The positive-square series ends at 1345 and the checked range extends
to the largest possible argument of the quadratic-order bound below.
-/

namespace OMA.A095812Certified

open scoped BigOperators

private def moment (weight : ℕ → ℕ) (power n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (weight i) ^ power

private def pairs (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, weight j * moment weight 1 (j + 1)

private def triples (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, weight k * pairs weight (k + 1)

private theorem moment_succ (weight : ℕ → ℕ) (power n : ℕ) :
    moment weight power (n + 1) = moment weight power n + weight n ^ power := by
  simp only [moment, Finset.sum_range_succ]

private theorem pairs_succ (weight : ℕ → ℕ) (n : ℕ) :
    pairs weight (n + 1) = pairs weight n + weight n * moment weight 1 (n + 1) := by
  simp only [pairs, Finset.sum_range_succ]

private theorem triples_succ (weight : ℕ → ℕ) (n : ℕ) :
    triples weight (n + 1) = triples weight n + weight n * pairs weight (n + 1) := by
  simp only [triples, Finset.sum_range_succ]

private theorem square_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 2 + moment weight 2 n = 2 * pairs weight n := by
  induction n with
  | zero => simp [moment, pairs]
  | succ n ih =>
    rw [moment_succ weight 1, moment_succ weight 2, pairs_succ,
      moment_succ weight 1, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 2 + (moment weight 2 n + weight n ^ 2) =
          (moment weight 1 n ^ 2 + moment weight 2 n) +
            2 * weight n * moment weight 1 n + 2 * weight n ^ 2 := by ring
      _ = _ := by rw [ih]; ring

private theorem cube_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 3 + 3 * moment weight 1 n * moment weight 2 n +
      2 * moment weight 3 n = 6 * triples weight n := by
  induction n with
  | zero => simp [moment, triples]
  | succ n ih =>
    simp only [moment_succ, triples_succ, pairs_succ, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 3 +
          3 * (moment weight 1 n + weight n) * (moment weight 2 n + weight n ^ 2) +
          2 * (moment weight 3 n + weight n ^ 3) =
        (moment weight 1 n ^ 3 + 3 * moment weight 1 n * moment weight 2 n +
          2 * moment weight 3 n) +
          3 * weight n * (moment weight 1 n ^ 2 + moment weight 2 n) +
          6 * weight n ^ 2 * moment weight 1 n + 6 * weight n ^ 3 := by ring
      _ = _ := by rw [ih, square_moment weight n]; ring

/-- Store a block of square monomials relative to its least exponent. -/
private def squareBlock (multiplier bound : ℕ) : ℕ → ℕ → ℕ
  | 0, first => if first < bound then 1 else 0
  | depth + 1, first =>
    let middle := first + 2 ^ depth
    let offset := 25 * multiplier * ((middle + 1) ^ 2 - (first + 1) ^ 2)
    squareBlock multiplier bound depth first +
      (squareBlock multiplier bound depth middle <<< offset)

private def squareSeries (multiplier : ℕ) : ℕ :=
  squareBlock multiplier 1345 11 0 <<< (25 * multiplier)

private def consecutiveSlots (first step count : ℕ) : ℕ :=
  let stride := 25 * step
  ((((1 : ℕ) <<< (stride * count)) - 1) /
    (((1 : ℕ) <<< stride) - 1)) <<< (25 * first)

private def residueBounds : List (ℕ × ℕ) :=
  [(1, 1809322), (2, 1809322), (3, 1809322), (5, 1809322), (6, 1809322)]

private def residueMask (maximum : ℕ) (box : ℕ × ℕ) : ℕ :=
  let lower := maximum + 1
  let first := lower + (box.1 + 8 - lower % 8) % 8
  if first ≤ box.2 then
    consecutiveSlots first 8 ((box.2 - first) / 8 + 1) <<< 24
  else 0

private def forbiddenSlots (maximum : ℕ) : ℕ :=
  residueBounds.foldl (fun mask box => mask ||| residueMask maximum box) 0

private def checkIndex (numerator repeated index : ℕ) : Bool :=
  let target := 6 * (index + 1)
  let guard := 2 ^ (24 : ℕ)
  let atLeast := numerator + (guard - target) * repeated
  let strictlyAbove := numerator + (guard - target - 1) * repeated
  ((atLeast ^^^ strictlyAbove) &&&
    forbiddenSlots (OMA.S_oeis_a095812.vals.getD index 0)) == 0

private def checkAll : Bool :=
  let s1 := squareSeries 1
  let s2 := squareSeries 2
  let s3 := squareSeries 3
  let numerator := s1 ^ 3 + 3 * s1 * s2 + 2 * s3
  let repeated := consecutiveSlots 0 1 1809323
  (List.range 34).all (fun i => checkIndex numerator repeated i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_masks : checkAll = true := by decide +kernel

end OMA.A095812Certified

namespace OMA.A095812Certified

open scoped BigOperators

private def packDigits (base : ℕ) (digit : ℕ → ℕ) (length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range length, digit i * base ^ i

private theorem packDigits_succ (base : ℕ) (digit : ℕ → ℕ) (length : ℕ) :
    packDigits base digit (length + 1) =
      digit 0 + base * packDigits base (fun i => digit (i + 1)) length := by
  unfold packDigits
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm (digit 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ']
  ring

private theorem extract_digit (base : ℕ) (basePositive : 0 < base)
    (digit : ℕ → ℕ) (length index : ℕ) (within : index < length)
    (small : ∀ j < length, digit j < base) :
    (packDigits base digit length / base ^ index) % base = digit index := by
  induction length generalizing digit index with
  | zero => omega
  | succ length ih =>
    have firstSmall := small 0 (Nat.zero_lt_succ _)
    rw [packDigits_succ]
    cases index with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt firstSmall
    | succ index =>
      have remove :
          (digit 0 + base * packDigits base (fun i => digit (i + 1)) length) / base =
            packDigits base (fun i => digit (i + 1)) length := by
        rw [Nat.add_mul_div_left _ _ basePositive, Nat.div_eq_of_lt firstSmall, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, remove]
      exact ih (fun i => digit (i + 1)) index (by omega) (fun i hi => small (i + 1) (by omega))

private theorem packDigits_add (base : ℕ) (f g : ℕ → ℕ) (length : ℕ) :
    packDigits base (fun i => f i + g i) length =
      packDigits base f length + packDigits base g length := by
  simp only [packDigits, add_mul, Finset.sum_add_distrib]

private theorem packDigits_mul (base multiplier : ℕ) (digit : ℕ → ℕ) (length : ℕ) :
    packDigits base (fun i => multiplier * digit i) length =
      multiplier * packDigits base digit length := by
  simp only [packDigits, Finset.mul_sum, mul_assoc]

private theorem get_slot_bit (x i b : ℕ) (hb : b < 25) :
    (x / (2 ^ 25 : ℕ) ^ i % 2 ^ 25).testBit b = x.testBit (25 * i + b) := by
  rw [show (2 ^ 25 : ℕ) ^ i = 2 ^ (25 * i) by rw [pow_mul]]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hb, Nat.add_comm]

private theorem mask_ne_zero (a b mask i : ℕ)
    (slotA : a / (2 ^ 25 : ℕ) ^ i % 2 ^ 25 = 2 ^ 24)
    (slotB : b / (2 ^ 25 : ℕ) ^ i % 2 ^ 25 = 2 ^ 24 - 1)
    (marked : mask.testBit (25 * i + 24) = true) :
    ((a ^^^ b) &&& mask) ≠ 0 := by
  have aBit : a.testBit (25 * i + 24) = true := by
    rw [← get_slot_bit a i 24 (by decide), slotA]
    decide
  have bBit : b.testBit (25 * i + 24) = false := by
    rw [← get_slot_bit b i 24 (by decide), slotB]
    decide
  intro hzero
  have bit := congrArg (fun x : ℕ => x.testBit (25 * i + 24)) hzero
  simp [Nat.testBit_and, Nat.testBit_xor, aBit, bBit, marked] at bit

private theorem power_geometric (q length : ℕ) (positive : 0 < q) :
    q ^ length = (q - 1) * (∑ i ∈ Finset.range length, q ^ i) + 1 := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hq : q = 1 + (q - 1) := by omega
    calc
      q ^ length * q = q ^ length * (1 + (q - 1)) :=
        congrArg (q ^ length * ·) hq
      _ = q ^ length + (q - 1) * q ^ length := by ring
      _ = ((q - 1) * (∑ i ∈ Finset.range length, q ^ i) + 1) +
          (q - 1) * q ^ length :=
        congrArg (· + (q - 1) * q ^ length) ih
      _ = _ := by ring

private theorem geometric_quotient (q length : ℕ) (large : 1 < q) :
    (q ^ length - 1) / (q - 1) = ∑ i ∈ Finset.range length, q ^ i := by
  apply Nat.div_eq_of_eq_mul_right (show 0 < q - 1 by omega)
  rw [power_geometric q length (by omega), Nat.add_sub_cancel]

private theorem consecutiveSlots_eq_sum (first step count : ℕ) (stepPositive : 0 < step) :
    consecutiveSlots first step count =
      ∑ j ∈ Finset.range count, (2 ^ 25 : ℕ) ^ (first + step * j) := by
  have growth : 1 < (2 : ℕ) ^ (25 * step) := by
    exact one_lt_pow₀ (by decide) (by omega)
  simp only [consecutiveSlots, Nat.shiftLeft_eq, one_mul]
  rw [pow_mul, geometric_quotient _ _ growth, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 ^ (25 * step * j) : ℕ)]
  congr 1
  simp [Nat.mul_assoc]

private theorem squareBlock_eq_sum (multiplier bound depth first : ℕ) :
    squareBlock multiplier bound depth first =
      ∑ j ∈ Finset.range (2 ^ depth),
        if first + j < bound then
          (2 : ℕ) ^ (25 * multiplier * ((first + j + 1) ^ 2 - (first + 1) ^ 2))
        else 0 := by
  induction depth generalizing first with
  | zero => simp [squareBlock]
  | succ depth ih =>
    rw [squareBlock, ih first, ih (first + 2 ^ depth)]
    rw [show (2 : ℕ) ^ (depth + 1) = 2 ^ depth + 2 ^ depth by rw [pow_succ]; omega,
      Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [← add_assoc]
    by_cases inside : first + 2 ^ depth + j < bound
    · simp only [if_pos inside]
      have low : (first + 1) ^ 2 ≤ (first + 2 ^ depth + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right first _) 1) 2
      have high : (first + 2 ^ depth + 1) ^ 2 ≤ (first + 2 ^ depth + j + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have offset :
          ((first + 2 ^ depth + j + 1) ^ 2 - (first + 2 ^ depth + 1) ^ 2) +
              ((first + 2 ^ depth + 1) ^ 2 - (first + 1) ^ 2) =
            (first + 2 ^ depth + j + 1) ^ 2 - (first + 1) ^ 2 := by omega
      rw [← pow_add, ← Nat.mul_add, offset]
    · simp [inside]

private theorem squareSeries_eq_moment (multiplier : ℕ) :
    squareSeries multiplier =
      moment (fun i => (2 ^ 25 : ℕ) ^ ((i + 1) ^ 2)) multiplier 1345 := by
  simp only [squareSeries, squareBlock_eq_sum, Nat.shiftLeft_eq, Finset.sum_mul,
    zero_add, one_pow, moment]
  have hfilter : (Finset.range (2 ^ 11)).filter (fun j => j < 1345) = Finset.range 1345 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    norm_num
    omega
  calc
    _ = ∑ j ∈ Finset.range (2 ^ 11),
        if j < 1345 then ((2 ^ 25 : ℕ) ^ ((j + 1) ^ 2)) ^ multiplier else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases inside : j < 1345
      · simp only [if_pos inside]
        have low : 1 ≤ (j + 1) ^ 2 := by
          simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ j + 1 by omega) 2
        have exponent :
            25 * multiplier * ((j + 1) ^ 2 - 1) + 25 * multiplier =
              25 * ((j + 1) ^ 2 * multiplier) := by
          calc
            _ = 25 * multiplier * (((j + 1) ^ 2 - 1) + 1) := by ring
            _ = _ := by rw [Nat.sub_add_cancel low]; ring
        rw [← pow_add, exponent, pow_mul, pow_mul]
      · simp [inside]
    _ = _ := by rw [← Finset.sum_filter, hfilter]

end OMA.A095812Certified

namespace OMA.A095812Certified

open scoped BigOperators

private abbrev TripleIndex := Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- The indices of a nondecreasing triple, stored in reverse order. -/
private def tripleIndices (cap : ℕ) : Finset TripleIndex :=
  (Finset.range cap).sigma (fun k => (Finset.range (k + 1)).sigma (fun j => Finset.range (j + 1)))

private def squaredTotal (t : TripleIndex) : ℕ :=
  (t.2.2 + 1) ^ 2 + (t.2.1 + 1) ^ 2 + (t.1 + 1) ^ 2

private def fiberCount (cap m : ℕ) : ℕ :=
  ((tripleIndices cap).filter (fun t => squaredTotal t = m)).card

private abbrev slotLength (cap : ℕ) : ℕ := 3 * cap ^ 2 + 1

private theorem mem_tripleIndices (cap : ℕ) (t : TripleIndex) :
    t ∈ tripleIndices cap ↔ t.1 < cap ∧ t.2.1 ≤ t.1 ∧ t.2.2 ≤ t.2.1 := by
  simp only [tripleIndices, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]

private theorem total_lt_length (cap : ℕ) (t : TripleIndex) (ht : t ∈ tripleIndices cap) :
    squaredTotal t < slotLength cap := by
  obtain ⟨hk, hj, hi⟩ := (mem_tripleIndices cap t).mp ht
  have hc : (t.1 + 1) ^ 2 ≤ cap ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hb : (t.2.1 + 1) ^ 2 ≤ cap ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ha : (t.2.2 + 1) ^ 2 ≤ cap ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp [squaredTotal, slotLength]
  omega

private theorem fiberCount_le (cap m : ℕ) : fiberCount cap m ≤ cap ^ 2 := by
  have hcard : ((Finset.range cap) ×ˢ (Finset.range cap)).card = cap ^ 2 := by
    simp [Finset.card_product, pow_two]
  rw [← hcard, fiberCount]
  refine Finset.card_le_card_of_injOn (fun t : TripleIndex => (t.1, t.2.1)) ?_ ?_
  · intro t ht
    obtain ⟨hk, hj, _⟩ := (mem_tripleIndices cap t).mp (Finset.mem_filter.mp ht).1
    change (t.1, t.2.1) ∈ (Finset.range cap ×ˢ Finset.range cap)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr (hj.trans_lt hk)⟩
  · rintro ⟨k, j, i⟩ ht ⟨k', j', i'⟩ hu heq
    have hk : k = k' := congrArg Prod.fst heq
    have hj : j = j' := congrArg Prod.snd heq
    subst k'
    subst j'
    have ht' := (Finset.mem_filter.mp ht).2
    have hu' := (Finset.mem_filter.mp hu).2
    dsimp [squaredTotal] at ht' hu'
    have hi : i = i' := by
      rcases lt_trichotomy i i' with lt | eq | gt
      · have h : (i + 1) ^ 2 < (i' + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
      · exact eq
      · have h : (i' + 1) ^ 2 < (i + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
    subst i'
    rfl

private theorem fiberCount_eq_r (cap : ℕ) {m : ℕ} (hm : m < (cap + 1) ^ 2) :
    fiberCount cap m = OMA.S_oeis_a095812.r m := by
  unfold fiberCount OMA.S_oeis_a095812.r
  refine Finset.card_bij (fun t _ => (t.2.2 + 1, t.2.1 + 1, t.1 + 1)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨inside, total⟩ := Finset.mem_filter.mp ht
    obtain ⟨hk, hj, hi⟩ := (mem_tripleIndices cap t).mp inside
    have hc := Nat.le_mul_self (t.1 + 1)
    rw [← pow_two] at hc
    dsimp [squaredTotal] at total
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      by omega, by omega, total⟩
  · rintro ⟨k, j, i⟩ _ ⟨k', j', i'⟩ _ heq
    have hi : i + 1 = i' + 1 := congrArg Prod.fst heq
    have hj : j + 1 = j' + 1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) heq
    have hk : k + 1 = k' + 1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) heq
    have hi' : i = i' := by omega
    have hj' : j = j' := by omega
    have hk' : k = k' := by omega
    subst i'
    subst j'
    subst k'
    rfl
  · rintro ⟨a, b, c⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, hab, hbc, total⟩ := hz
    have bound : c ≤ cap := by
      by_contra! large
      have larger : (cap + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    refine ⟨⟨c - 1, b - 1, a - 1⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply (mem_tripleIndices cap _).mpr
      dsimp only
      exact ⟨by omega, by omega, by omega⟩
    · change (a - 1 + 1) ^ 2 + (b - 1 + 1) ^ 2 + (c - 1 + 1) ^ 2 = m
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]
      exact total
    · change (a - 1 + 1, b - 1 + 1, c - 1 + 1) = (a, b, c)
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]

private theorem fiber_weight_sum (cap : ℕ) :
    packDigits (2 ^ 25) (fiberCount cap) (slotLength cap) =
      ∑ t ∈ tripleIndices cap, (2 ^ 25 : ℕ) ^ squaredTotal t := by
  have maps : ∀ t ∈ tripleIndices cap, squaredTotal t ∈ Finset.range (slotLength cap) :=
    fun t ht => Finset.mem_range.mpr (total_lt_length cap t ht)
  unfold packDigits
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun t => (2 ^ 25 : ℕ) ^ squaredTotal t)]
  apply Finset.sum_congr rfl
  intro m hm
  calc
    fiberCount cap m * (2 ^ 25 : ℕ) ^ m =
        ∑ _t ∈ (tripleIndices cap).filter (fun t => squaredTotal t = m), (2 ^ 25 : ℕ) ^ m := by
      simp [fiberCount]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]

private theorem triple_weight_sum (cap : ℕ) :
    (∑ t ∈ tripleIndices cap, (2 ^ 25 : ℕ) ^ squaredTotal t) =
      triples (fun i => (2 ^ 25 : ℕ) ^ ((i + 1) ^ 2)) cap := by
  simp only [tripleIndices, Finset.sum_sigma, triples, pairs, moment, pow_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  simp [squaredTotal, pow_add, mul_comm]

private def packedNumber : ℕ :=
  squareSeries 1 ^ 3 + 3 * squareSeries 1 * squareSeries 2 + 2 * squareSeries 3

private theorem packedNumber_eq_digits :
    packedNumber = packDigits (2 ^ 25) (fun m => 6 * fiberCount 1345 m) (slotLength 1345) := by
  rw [packDigits_mul, fiber_weight_sum, triple_weight_sum, packedNumber,
    squareSeries_eq_moment 1, squareSeries_eq_moment 2, squareSeries_eq_moment 3]
  rw [cube_moment]

end OMA.A095812Certified

namespace OMA.A095812Certified

open scoped BigOperators
open OMA.S_oeis_a095812

private theorem pack_prefix (base count len : ℕ) (within : count ≤ len) :
    (∑ j ∈ Finset.range count, base ^ j) =
      packDigits base (fun i => if i < count then 1 else 0) len := by
  simp only [packDigits, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h : (Finset.range len).filter (fun i => i < count) =
      Finset.range count := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h]

private theorem repeated_eq_digits :
    consecutiveSlots 0 1 1809323 =
      packDigits (2 ^ 25) (fun i => if i < 1809323 then 1 else 0) (slotLength 1345) := by
  rw [consecutiveSlots_eq_sum 0 1 1809323 (by decide)]
  simpa only [zero_add, one_mul] using pack_prefix (2 ^ 25) 1809323 (slotLength 1345) (by decide)

private theorem guarded_slot (i bump : ℕ) (hi : i ≤ 1809322) (hb : bump ≤ 2 ^ 24) :
    (packedNumber + bump * consecutiveSlots 0 1 1809323) / (2 ^ 25 : ℕ) ^ i % 2 ^ 25 =
      6 * fiberCount 1345 i + bump := by
  let digits := fun j => 6 * fiberCount 1345 j + bump * (if j < 1809323 then 1 else 0)
  have packed : packDigits (2 ^ 25) digits (slotLength 1345) =
      packedNumber + bump * consecutiveSlots 0 1 1809323 := by
    dsimp only [digits]
    rw [packDigits_add, ← packedNumber_eq_digits, packDigits_mul, ← repeated_eq_digits]
  have small : ∀ j < slotLength 1345, digits j < 2 ^ 25 := by
    intro j hj
    have hjCount := fiberCount_le 1345 j
    by_cases inside : j < 1809323 <;> simp [digits, inside] <;> omega
  rw [← packed, extract_digit (2 ^ 25) (by decide) digits (slotLength 1345) i
    (by dsimp [slotLength]; omega) small]
  simp [digits, show i < 1809323 by omega]

private theorem consecutiveSlots_marked (first step count index : ℕ)
    (hs : 0 < step) (hi : index < count) :
    (consecutiveSlots first step count <<< 24).testBit
      (25 * (first + step * index) + 24) = true := by
  let slots := (Finset.range count).image (fun j => first + step * j)
  let digits := fun i => if i ∈ slots then 1 else 0
  let stop := first + step * count
  let m := first + step * index
  have allBelow : ∀ x ∈ slots, x < stop := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hs) first
  have marked : m ∈ slots := Finset.mem_image.mpr ⟨index, Finset.mem_range.mpr hi, rfl⟩
  have packed : consecutiveSlots first step count = packDigits (2 ^ 25) digits stop := by
    rw [consecutiveSlots_eq_sum first step count hs]
    simp only [packDigits, digits, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hf : (Finset.range stop).filter (fun i => i ∈ slots) = slots := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨allBelow x h, h⟩⟩
    rw [hf]
    symm
    apply Finset.sum_image
    intro i _ j _ heq
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel heq)
  have small : ∀ j < stop, digits j < 2 ^ 25 := by
    intro j _
    by_cases present : j ∈ slots <;> simp [digits, present]
  have hDigit : (consecutiveSlots first step count / (2 ^ 25 : ℕ) ^ m) % 2 ^ 25 = 1 := by
    rw [packed, extract_digit (2 ^ 25) (by decide) digits stop m (allBelow m marked) small]
    simp [digits, marked]
  have hBit : (consecutiveSlots first step count).testBit (25 * m) = true := by
    have bit0 : (consecutiveSlots first step count / (2 ^ 25 : ℕ) ^ m % 2 ^ 25).testBit 0 =
        true := by simpa only [hDigit] using Nat.testBit_one_zero
    rw [get_slot_bit _ _ 0 (by decide)] at bit0
    simpa only [Nat.add_zero] using bit0
  change (consecutiveSlots first step count <<< 24).testBit (25 * m + 24) = true
  simp [Nat.testBit_shiftLeft, hBit, show 24 ≤ 25 * m + 24 by omega]

private theorem foldl_or_preserves {α : Type*} (encode : α → ℕ) (items : List α)
    (mask bit : ℕ) (hMask : mask.testBit bit = true) :
    (items.foldl (fun a x => a ||| encode x) mask).testBit bit = true := by
  induction items generalizing mask with
  | nil => exact hMask
  | cons item items ih =>
    rw [List.foldl_cons]
    apply ih
    simp [Nat.testBit_or, hMask]

private theorem foldl_or_includes {α : Type*} (encode : α → ℕ) (items : List α)
    (mask bit : ℕ) (item : α) (member : item ∈ items)
    (hItem : (encode item).testBit bit = true) :
    (items.foldl (fun a x => a ||| encode x) mask).testBit bit = true := by
  induction items generalizing mask with
  | nil => simp at member
  | cons first rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with same | other
    · subst first
      apply foldl_or_preserves
      simp [Nat.testBit_or, hItem]
    · exact ih _ other

private theorem residueMask_marks (maximum residue limit m : ℕ) (hr : residue < 8)
    (hmod : m % 8 = residue) (lower : maximum < m) (upper : m ≤ limit) :
    (residueMask maximum (residue, limit)).testBit (25 * m + 24) = true := by
  let first := maximum + 1 + (residue + 8 - (maximum + 1) % 8) % 8
  have fmod : first % 8 = residue := by dsimp [first]; omega
  have fnear : first < maximum + 1 + 8 := by dsimp [first]; omega
  have fm : first ≤ m := by omega
  let index := (m - first) / 8
  have hm : m = first + 8 * index := by dsimp only [index]; omega
  have hi : index < (limit - first) / 8 + 1 := by dsimp only [index]; omega
  change (if first ≤ limit then
      consecutiveSlots first 8 ((limit - first) / 8 + 1) <<< 24 else 0).testBit
      (25 * m + 24) = true
  rw [if_pos (fm.trans upper)]
  simpa only [← hm] using
    consecutiveSlots_marked first 8 ((limit - first) / 8 + 1) index (by decide) hi

private theorem square_remainders (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have small : ∀ i : Fin 8, i.val ^ 2 % 8 = 0 ∨ i.val ^ 2 % 8 = 1 ∨ i.val ^ 2 % 8 = 4 := by
    decide +kernel
  have reduced : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    simpa only [pow_two] using Nat.mul_mod x x 8
  rw [reduced]
  exact small ⟨x % 8, Nat.mod_lt x (by decide)⟩

theorem count_zero_of_seven (m : ℕ) (hm : m % 8 = 7) : r m = 0 := by
  unfold r
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, b, c⟩ member
  have total := (Finset.mem_filter.mp member).2.2.2
  have rem : (((a ^ 2 % 8 + b ^ 2 % 8) % 8) + c ^ 2 % 8) % 8 = 7 := by
    rw [← Nat.add_mod (a ^ 2) (b ^ 2) 8, ← Nat.add_mod (a ^ 2 + b ^ 2) (c ^ 2) 8,
      total, hm]
  rcases square_remainders a with ha | ha | ha <;>
    rcases square_remainders b with hb | hb | hb <;>
      rcases square_remainders c with hc | hc | hc <;> omega

private theorem checked_index (i : ℕ) (hi : i < 34) :
    checkIndex packedNumber (consecutiveSlots 0 1 1809323) i = true := by
  exact List.all_eq_true.mp checked_masks i (List.mem_range.mpr hi)

theorem certified_upper (i m : ℕ) (hi : i < vals.length) (hm : m ≤ 1809322)
    (hmod : ¬ 4 ∣ m) (hc : r m = i + 1) : m ≤ vals.getD i 0 := by
  have hi' : i < 34 := by simpa only [vals, List.length_cons, List.length_nil] using hi
  have hfour : m % 4 ≠ 0 := fun h => hmod (Nat.dvd_of_mod_eq_zero h)
  have hseven : m % 8 ≠ 7 := fun h => by
    have hz := count_zero_of_seven m h
    omega
  have eligible : (m % 8, 1809322) ∈ residueBounds := by
    have cases : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
    rcases cases with h | h | h | h | h <;> simp [residueBounds, h]
  let maximum := vals.getD i 0
  change m ≤ maximum
  by_contra! outside
  let target := 6 * (i + 1)
  let bump := 2 ^ 24 - target
  let guardSlots := consecutiveSlots 0 1 1809323
  let a := packedNumber + bump * guardSlots
  let b := packedNumber + (bump - 1) * guardSlots
  have zero : ((a ^^^ b) &&& forbiddenSlots maximum) = 0 :=
    eq_of_beq (checked_index i hi')
  have targetEq : 6 * fiberCount 1345 m = target := by
    rw [fiberCount_eq_r 1345 (m := m) (by omega), hc]
  have targetUpper : target < 2 ^ 24 := by dsimp [target]; omega
  have bumpUpper : bump ≤ 2 ^ 24 := Nat.sub_le _ _
  have posBump : 0 < bump := by dsimp [bump]; omega
  have aEq : 6 * fiberCount 1345 m + bump = 2 ^ 24 := by dsimp only [bump]; omega
  have bEq : 6 * fiberCount 1345 m + (bump - 1) = 2 ^ 24 - 1 := by dsimp only [bump]; omega
  have slotA : a / (2 ^ 25 : ℕ) ^ m % 2 ^ 25 = 2 ^ 24 :=
    (guarded_slot m bump hm bumpUpper).trans aEq
  have slotB : b / (2 ^ 25 : ℕ) ^ m % 2 ^ 25 = 2 ^ 24 - 1 :=
    (guarded_slot m (bump - 1) hm (by omega)).trans bEq
  have marked : (forbiddenSlots maximum).testBit (25 * m + 24) = true :=
    foldl_or_includes (residueMask maximum) residueBounds 0 (25 * m + 24)
      (m % 8, 1809322) eligible
      (residueMask_marks maximum (m % 8) 1809322 m (Nat.mod_lt _ (by decide)) rfl outside hm)
  exact mask_ne_zero a b (forbiddenSlots maximum) m slotA slotB marked zero

end OMA.A095812Certified




namespace OMA.A095812Orders

open OMA.S_oeis_a095812

/-- Number of reduced primitive positive binary forms of discriminant `-D`.
On the boundary of the reduced domain we choose nonnegative middle coefficient. -/
noncomputable def classNumber (D : ℕ) : ℕ :=
  ((Finset.Icc 1 D ×ˢ Finset.Icc (-(D : ℤ)) (D : ℤ) ×ˢ Finset.Icc 1 D).filter
    (fun q => let a := q.1; let b := q.2.1; let c := q.2.2
              b.natAbs ≤ a ∧ a ≤ c ∧ ((b.natAbs = a ∨ a = c) → 0 ≤ b) ∧
              a.gcd (b.natAbs.gcd c) = 1 ∧ 4 * a * c = b.natAbs ^ 2 + D)).card

/-- Positive sorted square triples, with the same convention as the OEIS statement. -/
def parts (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun q => q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = n)

/-- Number of ordered positive primitive triples in one sorted orbit. -/
def orbitWeight (q : ℕ × ℕ × ℕ) : ℕ :=
  if q.1.gcd (q.2.1.gcd q.2.2) = 1 then
    if q.1 = q.2.2 then 1 else if q.1 = q.2.1 ∨ q.2.1 = q.2.2 then 3 else 6
  else 0

def positiveWeight (n : ℕ) : ℕ := (parts n).sum orbitWeight

/-- Positive, unordered primitive pairs on the coordinate planes. -/
def binaryCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun q => q.1 ≤ q.2 ∧ q.1.gcd q.2 = 1 ∧ q.1 ^ 2 + q.2 ^ 2 = n)).card

def oneOrTwo (n : ℕ) : Prop := n % 4 = 1 ∨ n % 4 = 2

theorem positiveWeight_le (n : ℕ) : positiveWeight n ≤ 6 * r n := by
  have each (q : ℕ × ℕ × ℕ) : orbitWeight q ≤ 6 := by
    unfold orbitWeight
    split_ifs <;> decide
  calc positiveWeight n ≤ ∑ _q ∈ parts n, (6 : ℕ) :=
         Finset.sum_le_sum (fun q _ => each q)
       _ = 6 * r n := by simp [r, parts, mul_comm]

private theorem positive_of_primitive (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hg : a.gcd (b.gcd c) = 1) : 0 < positiveWeight (a ^ 2 + b ^ 2 + c ^ 2) := by
  let n := a ^ 2 + b ^ 2 + c ^ 2
  have ha' := Nat.le_mul_self a
  have hb' := Nat.le_mul_self b
  have hc' := Nat.le_mul_self c
  rw [← pow_two] at ha' hb' hc'
  have mem : (a,b,c) ∈ parts n := by
    simp only [parts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨ha, by dsimp [n]; omega⟩, ⟨by omega, by dsimp [n]; omega⟩,
      ⟨by omega, by dsimp [n]; omega⟩⟩, hab, hbc, rfl⟩
  have pos : 0 < orbitWeight (a,b,c) := by
    simp only [orbitWeight, hg, if_true]
    split_ifs <;> decide
  exact pos.trans_le (Finset.single_le_sum (f := orbitWeight) (fun _ _ => Nat.zero_le _) mem)

/-- Divide an arbitrary positive triple by the gcd of all three coordinates.
The resulting primitive orbit has positive weight, even when the original orbit was imprimitive. -/
theorem primitive_core (n : ℕ) (hr : 0 < r n) :
    ∃ t s : ℕ, 3 ≤ t ∧ 0 < s ∧ n = t * s ^ 2 ∧ 0 < positiveWeight t := by
  obtain ⟨⟨a,b,c⟩, q⟩ := Finset.card_pos.mp hr
  change (a,b,c) ∈ parts n at q
  simp only [parts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at q
  obtain ⟨⟨⟨ha,_⟩, ⟨_,_⟩, ⟨_,_⟩⟩, hab,hbc,total⟩ := q
  let s := a.gcd (b.gcd c)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨u, hu⟩ : s ∣ a := Nat.gcd_dvd_left _ _
  obtain ⟨v, hv⟩ : s ∣ b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left b c)
  obtain ⟨w, hw⟩ : s ∣ c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right b c)
  have hg : u.gcd (v.gcd w) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hs
    calc s * u.gcd (v.gcd w) = (s*u).gcd ((s*v).gcd (s*w)) := by simp only [Nat.gcd_mul_left]
         _ = s * 1 := by rw [← hu, ← hv, ← hw, Nat.mul_one]
  have hpos : 0 < u := by
    by_contra! h
    have z : u = 0 := by omega
    rw [z, Nat.mul_zero] at hu
    omega
  have huv : u ≤ v := Nat.le_of_mul_le_mul_left (by simpa only [← hu, ← hv] using hab) hs
  have hvw : v ≤ w := Nat.le_of_mul_le_mul_left (by simpa only [← hv, ← hw] using hbc) hs
  have hsum : 3 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
    have h1 := Nat.pow_le_pow_left (show 1 ≤ u by omega) 2
    have h2 := Nat.pow_le_pow_left (show 1 ≤ v by omega) 2
    have h3 := Nat.pow_le_pow_left (show 1 ≤ w by omega) 2
    omega
  refine ⟨_,s,hsum,hs,?_,positive_of_primitive u v w hpos huv hvw hg⟩
  rw [← total,hu,hv,hw]
  ring

private theorem core_residue {t s n : ℕ} (h : n = t * s^2) (hr : oneOrTwo n) :
    Odd s ∧ oneOrTwo t := by
  unfold oneOrTwo at *
  have modd := Nat.mod_add_div s 2
  have ho : s % 2 = 1 := by
    by_contra! no
    have ev : s = 2 * (s/2) := by omega
    have multiple : n = 4 * (t * (s/2)^2) := by
      calc n = t * (2*(s/2))^2 := by conv_lhs => rw [h, ev]
           _ = _ := by ring
    omega
  have odd : Odd s := Nat.odd_iff.mpr ho
  obtain ⟨k,hk⟩ := odd
  have eq : n = t + 4 * (t*k*(k+1)) := by rw [h,hk]; ring
  exact ⟨Nat.odd_iff.mpr ho, by omega⟩

end OMA.A095812Orders

namespace OMA.R_oeis_a095812_R1_H2_R2

open OMA.S_oeis_a095812 OMA.A095812Orders OMA.A095812Certified

/-- Gauss's primitive three-square formula, with positive orbits and the
coordinate-plane orbits written separately. See O’Sullivan, arXiv:2408.14405, (1.3). -/
def H1 : Prop := ∀ n : ℕ, 3 < n →
  (n % 8 = 3 → 3 * classNumber n = positiveWeight n) ∧
  (oneOrTwo n → 3 * classNumber (4*n) = 2 * positiveWeight n + 6 * binaryCount n)

/-- Genus divisibility for an order whose radicand has a primitive binary representation. See Cox, Proposition 3.11. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → oneOrTwo n → 0 < binaryCount n →
  2 * binaryCount n ∣ classNumber (4*n)

/-- The two local estimates for increasing the conductor by one odd prime.
The binary orbit count grows by at most two. The ring class number grows by at least two.
See the conductor formula in Cremona and Sutherland, arXiv:2301.11169, (2.1). -/
def H3 : Prop := ∀ t p : ℕ, 3 < t → oneOrTwo t → p.Prime → Odd p →
  binaryCount (t*p^2) ≤ 2*binaryCount t ∧ 2*classNumber (4*t) ≤ classNumber (4*(t*p^2))

/-- Two bounds read directly from the complete Cremona–Sutherland small-order list.
The maximizing pairs (absolute discriminant, class number) are (991027,63) and (7237288,270).
The list is cmdiscs1000.txt at EndECNF commit 1cbb56fc. Kimura, arXiv:2610.21511,
Theorem 2 and the small-order comparison, gives the completeness argument. -/
def H4 : Prop :=
  (∀ n : ℕ, n % 8 = 3 → classNumber n ≤ 68 → n ≤ 991027) ∧
  (∀ n : ℕ, oneOrTwo n → classNumber (4*n) ≤ 272 → n ≤ 1809322)

private theorem odd_square_mod_four (t : ℕ) {s : ℕ} (odd : Odd s) :
    (t*s^2) % 4 = t % 4 := by
  obtain ⟨k,hk⟩ := odd
  have e : t*s^2 = t + 4*(t*k*(k+1)) := by rw [hk]; ring
  omega

/-- Iterating the one-prime estimates transports a class-number lower bound
and a primitive binary pair to the ends of an arbitrary odd conductor extension. -/
theorem transport_conductor (localBounds : H3) {t : ℕ} (ht : 3 < t) (rt : oneOrTwo t)
    (s : ℕ) (hs : 0 < s) (odd : Odd s) (upperPair : 0 < binaryCount (t*s^2)) :
    0 < binaryCount t ∧
      (4*binaryCount t ≤ classNumber (4*t) → 4*binaryCount (t*s^2) ≤ classNumber (4*(t*s^2))) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases one : s = 1
    · simpa only [one, one_pow, Nat.mul_one, imp_self, and_true] using upperPair
    obtain ⟨p, prime, u, eu⟩ := Nat.exists_prime_and_dvd one
    have up : 0 < u := by
      by_contra! hz
      have z : u = 0 := by omega
      rw [eu,z,Nat.mul_zero] at hs
      omega
    have lt : u < s := by
      simpa only [eu, Nat.one_mul] using Nat.mul_lt_mul_of_pos_right prime.one_lt up
    have oddPU := Nat.odd_mul.mp (eu ▸ odd : Odd (p*u))
    let m := t*u^2
    have hm : 3 < m := ht.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos up))
    have rm : oneOrTwo m := by
      simpa only [oneOrTwo, m, odd_square_mod_four t oddPU.2] using rt
    have e : t*s^2 = m*p^2 := by rw [eu]; dsimp [m]; ring
    obtain ⟨pairs, orders⟩ := localBounds m p hm rm prime oddPU.1
    rw [← e] at pairs orders
    have bm : 0 < binaryCount m := by omega
    obtain ⟨basePair, monotone⟩ := ih u lt up oddPU.2 bm
    refine ⟨basePair, fun low => ?_⟩
    have lowM : 4*binaryCount m ≤ classNumber (4*m) := monotone low
    omega

/-- At least half the primitive signed representations are away from coordinate planes
whenever a positive representation exists in these two residue classes. -/
theorem binary_share (gauss : H1) (genus : H2) (conductor : H3)
    {n : ℕ} (res : oneOrTwo n) (rep : 0 < r n) : 4*binaryCount n ≤ classNumber (4*n) := by
  by_cases binary : binaryCount n = 0
  · simp [binary]
  obtain ⟨t,s,ht,hs,eq,primitive⟩ := primitive_core n rep
  obtain ⟨odd,rt⟩ := OMA.A095812Orders.core_residue eq res
  have ht' : 3 < t := by
    have rem := rt
    unfold oneOrTwo at rem
    omega
  have hb : 0 < binaryCount (t*s^2) := by rw [← eq]; omega
  obtain ⟨bt, grow⟩ := transport_conductor conductor ht' rt s hs odd hb
  have primFormula := (gauss t ht').2 rt
  have strict : 2*binaryCount t < classNumber (4*t) := by omega
  obtain ⟨k,hk⟩ := genus t ht' rt bt
  have two : 2 ≤ k := by
    have z : k ≠ 0 := by
      intro e
      rw [e, Nat.mul_zero] at hk
      omega
    have o : k ≠ 1 := by
      intro e
      rw [e, Nat.mul_one] at hk
      omega
    omega
  have lower : 4*binaryCount t ≤ classNumber (4*t) := by
    have h := Nat.mul_le_mul_left (2*binaryCount t) two
    rw [← hk] at h
    omega
  have lg := grow lower
  rw [← eq] at lg
  exact lg

/-- The factor of eight covers positive triples with a nontrivial common divisor. -/
theorem classNumber_le_eight (gauss : H1) (genus : H2) (conductor : H3)
    {n : ℕ} (hn : 3 < n) (res : oneOrTwo n) (rep : 0 < r n) :
    classNumber (4*n) ≤ 8 * r n := by
  have formula := (gauss n hn).2 res
  have upper := positiveWeight_le n
  have lower := binary_share gauss genus conductor res rep
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a095812_R1.H2 := by
  intro gauss genus conductor tables i hi m hm
  obtain ⟨four,counted⟩ : ¬4 ∣ m ∧ r m = i+1 := hm
  have small : i < 34 := by simpa only [vals,List.length_cons,List.length_nil] using hi
  have rep : 0 < r m := by omega
  apply certified_upper i m hi _ four counted
  by_contra! large
  have gt : 3 < m := by omega
  by_cases three : m % 8 = 3
  · have eq := (gauss m gt).1 three
    have weight := positiveWeight_le m
    have bound : classNumber m ≤ 68 := by omega
    have lim := tables.1 m three bound
    omega
  · have seven : m % 8 ≠ 7 := fun h => by have := count_zero_of_seven m h; omega
    have nonzero : m % 4 ≠ 0 := fun h => four (Nat.dvd_of_mod_eq_zero h)
    have res : oneOrTwo m := by unfold oneOrTwo; omega
    have h := classNumber_le_eight gauss genus conductor gt res rep
    have lim := tables.2 m res (by omega)
    omega

end OMA.R_oeis_a095812_R1_H2_R2


namespace OMA.A095812Certified

open OMA.S_oeis_a095812

private def witnessCheck (packed i : ℕ) : Bool :=
  let m := vals.getD i 0
  decide (m ≤ 1809322 ∧ ¬4 ∣ m ∧ packed / (2^25 : ℕ)^m % 2^25 = 6*(i+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkedWitnesses : (List.range 34).all (witnessCheck packedNumber) = true := by
  decide +kernel

private theorem packed_count {m : ℕ} (hm : m ≤ 1809322) :
    packedNumber / (2^25 : ℕ)^m % 2^25 = 6*r m := by
  have eq := guarded_slot m 0 hm (by decide)
  simpa only [Nat.zero_mul, Nat.add_zero, fiberCount_eq_r 1345 (m := m) (by omega)] using eq

theorem witnesses (i : ℕ) (hi : i < vals.length) :
    let m := vals.getD i 0
    m ≤ 1809322 ∧ ¬4 ∣ m ∧ r m = i+1 := by
  have hi' : i < 34 := by simpa only [vals,List.length_cons,List.length_nil] using hi
  have raw := List.all_eq_true.mp checkedWitnesses i (List.mem_range.mpr hi')
  let m := vals.getD i 0
  obtain ⟨hm,mod4,count⟩ :
      m ≤ 1809322 ∧ ¬4 ∣ m ∧ packedNumber / (2^25 : ℕ)^m % 2^25 = 6*(i+1) :=
    of_decide_eq_true raw
  have eq := packed_count hm
  have exactCount : r m = i+1 := by omega
  exact ⟨hm,mod4,exactCount⟩

/-- All 34 finite maxima, including the witness in each fiber. -/
theorem bounded_greatest (i : ℕ) (hi : i < vals.length) :
    IsGreatest {m : ℕ | m ≤ 1809322 ∧ ¬4 ∣ m ∧ r m = i+1} (vals.getD i 0) := by
  refine ⟨witnesses i hi, ?_⟩
  intro m hm
  exact certified_upper i m hi hm.1 hm.2.1 hm.2.2

/-- The tabulated extremal order of discriminant −7237288 gives 67 positive partitions. -/
theorem count_at_upper_cutoff : r 1809322 = 67 := by
  have raw : packedNumber / (2^25 : ℕ)^1809322 % 2^25 = 402 := by decide +kernel
  have eq := packed_count (m := 1809322) (by decide)
  omega

end OMA.A095812Certified

namespace OMA.R_oeis_a095812_R1_H2_R2

open OMA.S_oeis_a095812 OMA.A095812Certified

theorem full_from_arithmetic (gauss : H1) (genus : H2) (conductor : H3) (tables : H4) :
    ∀ i : ℕ, i < vals.length →
      IsGreatest {m : ℕ | ¬4 ∣ m ∧ r m = i+1} (vals.getD i 0) := by
  intro i hi
  exact ⟨(witnesses i hi).2, main gauss genus conductor tables i hi⟩

end OMA.R_oeis_a095812_R1_H2_R2

namespace OMA.A095812Orders

/-- The principal reduced forms of discriminants −4n and −n. -/
theorem classNumber_four_pos {n : ℕ} (hn : 0 < n) : 0 < classNumber (4*n) := by
  unfold classNumber
  apply Finset.card_pos.mpr
  refine ⟨(1, (0 : ℤ), n), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  norm_num
  omega

theorem classNumber_three_pos {n : ℕ} (hn : n % 4 = 3) : 0 < classNumber n := by
  let c := (n+1)/4
  have e : 4*c = n+1 := by dsimp [c]; omega
  unfold classNumber
  apply Finset.card_pos.mpr
  refine ⟨(1, (1 : ℤ), c), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  norm_num
  omega

end OMA.A095812Orders

namespace OMA.R_oeis_a095812_R1_H2_R2

open OMA.S_oeis_a095812 OMA.A095812Certified OMA.A095812Orders

/-- An arithmetic consequence independent of the class-number tables and the finite search.
For n > 3 with 4 ∤ n, a positive representation gives a
positive primitive representation. No restriction is imposed on pairwise gcds. -/
theorem positive_primitive_iff (gauss : H1) (genus : H2) (conductor : H3)
    {n : ℕ} (hn : 3 < n) (four : ¬4 ∣ n) : 0 < positiveWeight n ↔ 0 < r n := by
  constructor
  · have small := positiveWeight_le n
    omega
  intro rep
  by_cases three : n % 8 = 3
  · have pos := classNumber_three_pos (n := n) (by omega)
    have formula := (gauss n hn).1 three
    omega
  have seven : n % 8 ≠ 7 := fun hz => by have := count_zero_of_seven n hz; omega
  have nonzero : n % 4 ≠ 0 := fun h => four (Nat.dvd_of_mod_eq_zero h)
  have res : oneOrTwo n := by unfold oneOrTwo; omega
  have hpos := classNumber_four_pos (n := n) (by omega)
  have lower := binary_share gauss genus conductor res rep
  have eq := (gauss n hn).2 res
  omega

end OMA.R_oeis_a095812_R1_H2_R2

#print axioms OMA.A095812Certified.certified_upper
#print axioms OMA.A095812Certified.witnesses
#print axioms OMA.A095812Certified.bounded_greatest
#print axioms OMA.A095812Certified.count_at_upper_cutoff
#print axioms OMA.A095812Orders.positiveWeight_le
#print axioms OMA.A095812Orders.primitive_core
#print axioms OMA.R_oeis_a095812_R1_H2_R2.classNumber_le_eight
#print axioms OMA.R_oeis_a095812_R1_H2_R2.main
#print axioms OMA.R_oeis_a095812_R1_H2_R2.full_from_arithmetic
#print axioms OMA.R_oeis_a095812_R1_H2_R2.transport_conductor
#print axioms OMA.R_oeis_a095812_R1_H2_R2.binary_share
#print axioms OMA.A095812Orders.classNumber_four_pos
#print axioms OMA.A095812Orders.classNumber_three_pos
#print axioms OMA.R_oeis_a095812_R1_H2_R2.positive_primitive_iff
