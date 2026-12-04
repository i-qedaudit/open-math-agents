import BoomerangPrimePowers

/-! A short Euclidean certificate for the restricted-word conjecture at all exponents. -/
namespace BoomerangCensus
open BoomerangWalk BoomerangIntegers BoomerangEuclid BoomerangMinimum BoomerangPrimePowers

theorem depth_le {p q : ℕ} (prime : p.Prime) (pq : 0 < q) (qp : q < p) :
    (runs p q).length ≤ q := by
  obtain ⟨good, eq⟩ := at_prime prime pq qp
  cases h : runs p q with
  | nil => simp at *
  | cons u us =>
    rw [h] at good eq
    have bound := (whole_bounds (positive_tail good)).2.2
    have y := congrArg Prod.snd eq
    change (whole us).1 = q at y
    simp only [List.length_cons]
    omega

def budget (p : ℕ) := (p ^ 2).log2

theorem affordable {p q : ℕ} (prime : p.Prime) (pq : 0 < q) (qp : q < p)
    (h : (runs p q).sum < budget p) : price p 1 q ≤ p * budget p := by
  have d := depth_le prime pq qp
  have prod := Nat.mul_le_mul_left p (show (runs p q).sum + 1 ≤ budget p by omega)
  rw [Nat.mul_add, Nat.mul_one] at prod
  simp only [price, BoomerangEuclid.slope, Nat.mul_one]
  omega

/-- Stop after a bounded number of divisions. Returning a sum means the descent finished. -/
def tally : ℕ → ℕ → ℕ → Option ℕ
  | 0, x, y => if y < x then none else some 0
  | fuel + 1, x, y =>
    if y < x then
      let u := (x - 1) / y
      (tally fuel y (x - u * y)).map (u + ·)
    else some 0

theorem tally_whole {us : List ℕ} (pos : Positive us) (fuel s : ℕ)
    (ok : tally fuel (whole us).1 (whole us).2 = some s) : s = us.sum := by
  induction us generalizing fuel s with
  | nil => cases fuel <;> simpa [whole, tally] using ok.symm
  | cons u us ih =>
    have good := positive_tail pos
    obtain ⟨b, a, _⟩ := whole_bounds good
    have pu := pos u (by simp)
    have le : (whole us).1 ≤ u * (whole us).1 := by
      simpa using Nat.mul_le_mul_right (whole us).1 (show 1 ≤ u from pu)
    have lt : (whole us).1 < u * (whole us).1 + (whole us).2 := by omega
    cases fuel with
    | zero => simp [whole, tally, lt] at ok
    | succ fuel =>
      simp only [whole, tally, if_pos lt, quotient b a, Nat.add_sub_cancel_left] at ok
      cases tail : tally fuel (whole us).1 (whole us).2 with
      | none => simp [tail] at ok
      | some t =>
        have hs := ih good fuel t tail
        simpa [tail, hs] using ok.symm

/-- Sample denominators on both sides of a fixed rational approximation to 1/φ. -/
def guess (p i : ℕ) : ℕ :=
  let center := p * 5702887 / 9227465
  if i % 2 = 0 then center - (i + 1) / 2 else center + (i + 1) / 2

def trial (p i : ℕ) : Bool :=
  let q := guess p i
  decide (0 < q ∧ q < p) &&
    match tally (budget p) p q with
    | none => false
    | some s => decide (s < budget p)

theorem trial_sound {p i : ℕ} (prime : p.Prime) (h : trial p i = true) :
    ∃ q, 0 < q ∧ q < p ∧ price p 1 q ≤ p * budget p := by
  let q := guess p i
  obtain ⟨bounds, hit⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pq, qp⟩ : 0 < q ∧ q < p := of_decide_eq_true bounds
  obtain ⟨pos, eq⟩ := at_prime prime pq qp
  change (match tally (budget p) p q with | none => false | some s => decide (s < budget p)) = true at hit
  cases t : tally (budget p) p q with
  | none => simp [t] at hit
  | some s =>
    have ok : tally (budget p) (whole (runs p q)).1 (whole (runs p q)).2 = some s := by simpa [eq] using t
    have small : s < budget p := by simpa [t] using hit
    rw [tally_whole pos (budget p) s ok] at small
    exact ⟨q, pq, qp, affordable prime pq qp small⟩

/-- Fast composite filters are used only when their divisibility is immediate. -/
def passes (p : ℕ) : Bool :=
  if p ≤ 1 then true else
  if 13 < p ∧ p.gcd 30030 ≠ 1 then true else
  (List.range 24).any (trial p)

theorem passes_sound {p : ℕ} (prime : p.Prime) (h : passes p = true) :
    ∃ q, 0 < q ∧ q < p ∧ price p 1 q ≤ p * budget p := by
  have hn : ¬ p ≤ 1 := by have := prime.one_lt; omega
  have filter : ¬(13 < p ∧ p.gcd 30030 ≠ 1) := by
    rintro ⟨large, ne⟩
    apply ne
    apply prime.coprime_iff_not_dvd.mpr
    intro dvd
    have small {j : ℕ} (hj : 0 < j) (le : j ≤ 13) (d : p ∣ j) : False := by
      have := Nat.le_of_dvd hj d
      omega
    change p ∣ 2 * 3 * 5 * 7 * 11 * 13 at dvd
    simp only [prime.dvd_mul] at dvd
    rcases dvd with (((((d|d)|d)|d)|d)|d) <;> exact small (by decide) (by decide) d
  simp only [passes, if_neg hn, if_neg filter] at h
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
  exact trial_sound prime hi

/-- Check the interval of length two to the power d starting at lo. -/
def sweep : ℕ → ℕ → Bool
  | 0, lo => passes lo
  | d + 1, lo => sweep d lo && sweep d (lo + 2 ^ d)

theorem sweep_hit {d lo p : ℕ} (h : sweep d lo = true) (lower : lo ≤ p) (upper : p < lo + 2 ^ d) :
    passes p = true := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at upper
    have eq : p = lo := by omega
    simpa [eq, sweep] using h
  | succ d ih =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    by_cases split : p < lo + 2 ^ d
    · exact ih left lower split
    · apply ih right (by omega)
      rw [pow_succ] at upper
      omega

theorem restricted_of_pass {p : ℕ} (prime : p.Prime) (h : passes p = true) (k : ℕ) :
    ∃ w : List Bool, Restricted (p ^ (k + 1)) w ∧ w.head? = some true ∧
      run (p ^ (k + 1)) w = 1 ∧ w.length = a (p ^ (k + 1)) := by
  obtain ⟨q, pq, qp, price⟩ := passes_sound prime h
  apply restricted_minimum prime _ pq qp price
  exact Nat.log2_self_le (pow_ne_zero _ prime.ne_zero)

end BoomerangCensus
