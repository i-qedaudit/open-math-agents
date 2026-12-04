import BoomerangEuclid

/-! Continued fractions with digits from one to five supply short Euclidean prefixes. -/
namespace ZarembaContinuants
open BoomerangWalk BoomerangIntegers BoomerangEuclid

def Digits (ds : List ℕ) : Prop := ∀ u ∈ ds, 0 < u ∧ u ≤ 5

/-- For [0; d₁,...,dₗ] record the denominator first and the numerator second. -/
def convergent : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | d :: ds => (d * (convergent ds).1 + (convergent ds).2, (convergent ds).1)

def Represented (p : ℕ) : Prop :=
  ∃ ds : List ℕ, ds ≠ [] ∧ Digits ds ∧ (convergent ds).1 = p

theorem digit_tail {d : ℕ} {ds : List ℕ} (h : Digits (d :: ds)) : Digits ds :=
  fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem digits_pos {ds : List ℕ} (h : Digits ds) : Positive ds := fun d hd => (h d hd).1

theorem conversion {ds : List ℕ} (nonempty : ds ≠ []) (h : Digits ds) :
    ∃ us, Digits us ∧ whole us = convergent ds := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    have hd := h d (by simp)
    by_cases empty : ds = []
    · subst ds
      by_cases one : d = 1
      · subst d
        exact ⟨[], by simp [Digits], rfl⟩
      · refine ⟨[d - 1], ?_, ?_⟩
        · intro u hu
          have eq : u = d - 1 := by simpa using hu
          omega
        · simp [whole, convergent]
          omega
    · obtain ⟨us, hu, pair⟩ := ih empty (digit_tail h)
      refine ⟨d :: us, ?_, ?_⟩
      · intro u mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact hd
        · exact hu u rest
      · simp [whole, convergent, pair]

theorem step_growth (d : ℕ) (lo : 0 < d) (hi : d ≤ 5)
    {a b : ℚ} (bb : 0 ≤ b) (ba : b ≤ a) :
    (27 / 20 : ℚ) ^ d * (5 * a + 2 * b) ≤ 5 * ((d : ℚ) * a + b) + 2 * a := by
  interval_cases d <;> norm_num <;> linarith

theorem weight {us : List ℕ} (h : Digits us) :
    7 * (27 / 20 : ℚ) ^ us.sum ≤ 5 * ((whole us).1 : ℚ) + 2 * ((whole us).2 : ℚ) := by
  induction us with
  | nil => norm_num [whole]
  | cons d ds ih =>
    have tail := digit_tail h
    have old := ih tail
    obtain ⟨lo, hi⟩ := h d (by simp)
    obtain ⟨b, ba, _⟩ := whole_bounds (digits_pos tail)
    have bb : (0 : ℚ) ≤ (whole ds).2 := by positivity
    have ab : ((whole ds).2 : ℚ) ≤ (whole ds).1 := by exact_mod_cast ba
    calc
      7 * (27 / 20 : ℚ) ^ (d :: ds).sum =
          (27 / 20 : ℚ) ^ d * (7 * (27 / 20 : ℚ) ^ ds.sum) := by rw [List.sum_cons, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left old (by positivity)
      _ ≤ _ := by simpa [whole] using step_growth d lo hi bb ab

theorem short_prefix {p : ℕ} (prime : p.Prime) (h : Represented p) :
    ∃ q, 0 < q ∧ q < p ∧ (27 / 20 : ℚ) ^ (runs p q).sum ≤ p := by
  obtain ⟨ds, ne, digits, den⟩ := h
  obtain ⟨us, bounded, pair⟩ := conversion ne digits
  have pos := digits_pos bounded
  have x : (whole us).1 = p := (congrArg Prod.fst pair).trans den
  let q := (whole us).2
  obtain ⟨pq, qp, len⟩ := whole_bounds pos
  have strict : q < p := by
    cases us with
    | nil => change 1 = p at x; have := prime.one_lt; omega
    | cons u us =>
      have pu := pos u (by simp)
      obtain ⟨b, _, _⟩ := whole_bounds (positive_tail pos)
      have le : (whole us).1 ≤ u * (whole us).1 := by
        simpa using Nat.mul_le_mul_right (whole us).1 (show 1 ≤ u from pu)
      change u * (whole us).1 + (whole us).2 = p at x
      change (whole us).1 < p
      omega
  have back := decode_whole pos (fuel := p) (by omega)
  change decode p (whole us).1 q = us at back
  rw [x] at back
  refine ⟨q, pq, strict, ?_⟩
  change (27 / 20 : ℚ) ^ (decode p p q).sum ≤ p
  rw [back]
  have bound := weight bounded
  rw [x] at bound
  have small : ((whole us).2 : ℚ) ≤ p := by exact_mod_cast (x ▸ qp)
  linarith

theorem ceiling {p S : ℕ} (large : 100 ≤ p) (bound : (27 / 20 : ℚ) ^ S ≤ p) :
    (7 / 4 : ℚ) ^ (S + 1) ≤ (p : ℚ) ^ 2 := by
  by_cases few : S < 14
  · have h := pow_le_pow_right₀ (a := (7 / 4 : ℚ)) (by norm_num) (show S + 1 ≤ 14 by omega)
    have small : (7 / 4 : ℚ) ^ 14 ≤ (100 : ℚ) ^ 2 := by norm_num
    have hp : (100 : ℚ) ≤ p := by exact_mod_cast large
    exact h.trans (small.trans (pow_le_pow_left₀ (by norm_num) hp 2))
  · have initial : (7 / 4 : ℚ) ≤ (729 / 700 : ℚ) ^ 14 := by norm_num
    have gain := initial.trans (pow_le_pow_right₀ (a := (729 / 700 : ℚ)) (by norm_num) (show 14 ≤ S by omega))
    calc
      (7 / 4 : ℚ) ^ (S + 1) = (7 / 4 : ℚ) ^ S * (7 / 4) := pow_succ _ _
      _ ≤ (7 / 4 : ℚ) ^ S * (729 / 700 : ℚ) ^ S := mul_le_mul_of_nonneg_left gain (by positivity)
      _ = ((27 / 20 : ℚ) ^ S) ^ 2 := by
        rw [← mul_pow, ← pow_mul, Nat.mul_comm S 2, pow_mul]
        norm_num
      _ ≤ (p : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) bound 2

end ZarembaContinuants
