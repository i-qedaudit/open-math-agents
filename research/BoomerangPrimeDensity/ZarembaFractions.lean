import ZarembaContinuants

/-! The continuant representation counts the actual reduced denominators in Zaremba's problem. -/
namespace ZarembaFractions
open ZarembaContinuants

def fraction : List ℕ → ℚ
  | [] => 0
  | d :: ds => 1 / ((d : ℚ) + fraction ds)

theorem coprime (ds : List ℕ) : (convergent ds).1.Coprime (convergent ds).2 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    change (d * (convergent ds).1 + (convergent ds).2).Coprime (convergent ds).1
    simpa using ih.symm

theorem denominator_pos {ds : List ℕ} (digits : Digits ds) : 0 < (convergent ds).1 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := (digits d (by simp)).1
    have rest := ih (digit_tail digits)
    change 0 < d * (convergent ds).1 + (convergent ds).2
    exact Nat.add_pos_left (Nat.mul_pos hd rest) _

theorem fraction_value {ds : List ℕ} (digits : Digits ds) :
    fraction ds = ((convergent ds).2 : ℚ) / (convergent ds).1 := by
  induction ds with
  | nil => norm_num [fraction, convergent]
  | cons d ds ih =>
    have tail := digit_tail digits
    have pos : ((convergent ds).1 : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos tail).ne'
    rw [fraction, ih tail]
    change 1 / ((d : ℚ) + (convergent ds).2 / (convergent ds).1) =
      ((convergent ds).1 : ℚ) / ((d * (convergent ds).1 + (convergent ds).2 : ℕ) : ℚ)
    push_cast
    rw [add_div' _ _ _ pos, one_div, inv_div]

theorem reduced_denominator {ds : List ℕ} (digits : Digits ds) :
    (fraction ds).den = (convergent ds).1 := by
  rw [fraction_value digits]
  have dp : (0 : ℤ) < ((convergent ds).1 : ℤ) := by exact_mod_cast denominator_pos digits
  have rel : ((convergent ds).2 : ℤ).natAbs.Coprime ((convergent ds).1 : ℤ).natAbs := by
    simpa using (coprime ds).symm
  have eq := Rat.den_div_eq_of_coprime dp rel
  simpa only [Int.cast_natCast, Int.natCast_inj] using eq

theorem represented_iff (p : ℕ) :
    Represented p ↔ ∃ ds : List ℕ, ds ≠ [] ∧ Digits ds ∧ (fraction ds).den = p := by
  constructor
  · rintro ⟨ds, ne, digits, eq⟩
    exact ⟨ds, ne, digits, (reduced_denominator digits).trans eq⟩
  · rintro ⟨ds, ne, digits, eq⟩
    exact ⟨ds, ne, digits, (reduced_denominator digits).symm.trans eq⟩

end ZarembaFractions
