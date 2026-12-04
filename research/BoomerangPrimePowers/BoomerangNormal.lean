import BoomerangResidues
import BoomerangIntegers

/-! A return with common scale p is integral through its penultimate run. -/
namespace BoomerangNormal
open BoomerangWalk BoomerangMatrix BoomerangIntegers BoomerangResidues

/-- Every first coordinate immediately before a run in this prefix is strictly below p. -/
def Safe (p n : ℕ) : List ℕ → Prop
  | [] => True
  | _ :: rs => Safe p n rs ∧ (state n rs).1 < p

theorem classifies {p : ℕ} (prime : p.Prime) (e : ℕ) (rs : List ℕ)
    (pos : Positive rs) (safe : Safe p (p ^ e) rs) : Integral (p ^ e) rs ∨ Block p (state (p ^ e) rs) := by
  let n := p ^ e
  have pn : 0 < n := pow_pos prime.pos _
  induction rs with
  | nil => exact Or.inl ⟨[], by simp [Positive], rfl⟩
  | cons r rs ih =>
    obtain ⟨earlier, small⟩ := safe
    have older := ih (positive_tail pos) earlier
    have pr := pos r (by simp)
    by_cases div : n ∣ r
    · obtain ⟨u, ru⟩ := div
      have pu : 0 < u := by rcases Nat.eq_zero_or_pos u with h|h <;> simp_all
      rcases older with ⟨us, h, eq⟩|bad
      · left
        exact ⟨u :: us, fun i hi => (List.mem_cons.mp hi).elim (fun ei => ei ▸ pu) (h i), by rw [eq, ru]; rfl⟩
      · right
        change Block p (tilt ((r : ℚ) / n) (state n rs))
        have scalar : (r : ℚ) / n = u := by rw [ru, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity : (n : ℚ) ≠ 0)]
        rw [scalar]
        exact extend_block pu bad
    · right
      have pre : ∃ D : ℕ, 0 < D ∧ UnitFirst p D (state n rs) := by
        rcases older with ⟨us, good, eq⟩|bad
        · rw [eq, whole_state pn] at small ⊢
          change ((whole us).1 : ℚ) < p at small
          have hs : (whole us).1 < p := by exact_mod_cast small
          obtain ⟨b, a, _⟩ := whole_bounds good
          exact ⟨1, by decide, (whole us).1, (whole us).2,
            fun dv => hs.not_ge (Nat.le_of_dvd (by omega) dv), by simp [vector]⟩
        · obtain ⟨D, pd, _, v⟩ := block_first prime small.le bad
          exact ⟨D, pd, v⟩
      obtain ⟨D, pd, first⟩ := pre
      have new := project prime e div first pd
      have g := state_ge_one n (r :: rs)
      exact start_block g.1 g.2 new

theorem safe_from_bounds {p n : ℕ} (pn : 0 < n) {rs : List ℕ} (pos : Positive rs)
    (a : (state n rs).1 ≤ p) (b : (state n rs).2 < p) : Safe p n rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    have pr := pos r (by simp)
    have first := (state_ge_one n rs).1
    have extra : 0 < (r : ℚ) / n * (state n rs).1 :=
      mul_pos (by positivity) (by linarith)
    change (r : ℚ) / n * (state n rs).1 + (state n rs).2 ≤ p at a
    change (state n rs).1 < p at b
    exact ⟨ih (positive_tail pos) b.le (by linarith), b⟩

/-- All runs before the final run are integral when the final pair equals (p,p). -/
theorem integral_prefix {p : ℕ} (prime : p.Prime) (e r : ℕ) (rs : List ℕ)
    (pos : Positive (r :: rs)) (ret : state (p ^ e) (r :: rs) = ((p : ℚ), (p : ℚ))) : Integral (p ^ e) rs := by
  let n := p ^ e
  have pn : 0 < n := pow_pos prime.pos _
  have a := congrArg Prod.fst ret
  have b := congrArg Prod.snd ret
  change (r : ℚ) / n * (state n rs).1 + (state n rs).2 = p at a
  change (state n rs).1 = p at b
  have pr := pos r (by simp)
  have t : 0 < (r : ℚ) / n * (state n rs).1 := by rw [b]; have h := prime.pos; positivity
  have safe := safe_from_bounds pn (positive_tail pos) b.le (by linarith : (state n rs).2 < p)
  rcases classifies prime e rs (positive_tail pos) safe with good|bad
  · exact good
  · exact (nonintegral_first (block_first prime b.le bad) b).elim

end BoomerangNormal
