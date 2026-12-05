import Mixing

namespace OctalDelay
open OMA.S_oeis_a306599

/-- Digits are little-endian. The remaining fields specify a single unit transfer between
two mirrored digits of the doubled word, and the power of two in the resulting gcd. -/
structure ResidueRow where
  digits : List ℕ
  place : ℕ
  raise : Bool
  exponent : ℕ

private abbrev value := Nat.ofDigits (8 : ℕ)
private def width (r : ResidueRow) := 72 + r.digits.length % 2
private def doubled (r : ResidueRow) :=
  r.digits ++ List.replicate (width r - r.digits.length) 0 ++ r.digits
private def variant (r : ResidueRow) : List ℕ :=
  let w := doubled r
  let j := w.length - 1 - r.place
  let lo := w[r.place]?.getD 0
  let hi := w[j]?.getD 0
  (w.set r.place (if r.raise then lo+1 else lo-1)).set j (if r.raise then hi-1 else hi+1)

def AllResidues (t : ℕ) : Prop :=
  ∀ d a H : ℕ, Odd d → ∃ N : ℕ, H < N ∧ N ≡ a [MOD d] ∧ FirstHit N t

private abbrev rowRequirements (r : ResidueRow) :=
  good r.digits = true ∧ 0 < value r.digits ∧ good (doubled r) = true ∧
  good (variant r) = true ∧ 0 < value (doubled r) ∧ 0 < value (variant r) ∧
  (doubled r).length = (variant r).length ∧
  value (doubled r) = factor (8^(width r)) 1 * value r.digits ∧
  value (doubled r) + value (doubled r).reverse = value (variant r) + value (variant r).reverse ∧
  (value (doubled r)).gcd (value (variant r)) = 2^r.exponent

private theorem row_residues (r : ResidueRow) (t : ℕ) (hr : rowRequirements r)
    (ht : FirstHit (value r.digits) (t+1))
    (hw : (Nat.digits 8 (step^[t+1] (value r.digits))).length ≤ 72) : AllResidues (t+1) := by
  obtain ⟨_,hp,gd,gv,hd,hv,hl,hm,he,hg⟩ := hr
  have hlen : (Nat.digits 8 (value (doubled r))).length = (Nat.digits 8 (value (variant r))).length := by
    rwa [canonical gd, canonical gv]
  have hstep : step (value (doubled r)) = step (value (variant r)) := by
    simpa only [step, canonical gd, canonical gv] using he
  have hhit : FirstHit (value (doubled r)) (t+1) := by
    rw [hm]
    apply first_hit_copy _ _ _ _ hp _ ht
    exact le_trans hw (Nat.le_add_right _ _)
  intro d a H hodd
  exact all_residues_of_pair _ _ t r.exponent d a H hd hv hlen hstep hg hhit hodd

def checkResidues : List ResidueRow → Bool
  | [] => false
  | [r] => decide (good r.digits = true ∧ r.digits.reverse = r.digits ∧ r.digits.length ≤ 72)
  | r::s::ss => decide (rowRequirements r ∧ r.digits.reverse ≠ r.digits ∧
        value r.digits + value r.digits.reverse = value s.digits) && checkResidues (s::ss)

theorem checkResidues_sound (r : ResidueRow) (rs : List ResidueRow)
    (h : checkResidues (r::rs) = true) :
    FirstHit (value r.digits) rs.length ∧
      (Nat.digits 8 (step^[rs.length] (value r.digits))).length ≤ 72 ∧
      ∀ t : ℕ, 0 < t → t ≤ rs.length → AllResidues t := by
  induction rs generalizing r with
  | nil =>
    have hh : good r.digits = true ∧ r.digits.reverse = r.digits ∧ r.digits.length ≤ 72 := by
      simpa only [checkResidues, decide_eq_true_eq] using h
    refine ⟨⟨?_, by simp⟩, ?_, fun t hp ht => False.elim (by simpa using (not_lt_of_ge ht hp))⟩
    · simpa only [List.length_nil, Function.iterate_zero_apply, IsOctalPalindrome, canonical hh.1] using hh.2.1
    · simpa only [List.length_nil, Function.iterate_zero_apply, canonical hh.1] using hh.2.2
  | cons s ss ih =>
    have hh : (rowRequirements r ∧ r.digits.reverse ≠ r.digits ∧
        value r.digits + value r.digits.reverse = value s.digits) ∧ checkResidues (s::ss) = true := by
      simpa only [checkResidues, Bool.and_eq_true, decide_eq_true_eq] using h
    obtain ⟨⟨hr,hn,he⟩, hs⟩ := hh
    obtain ⟨tailHit,tailWidth,tailClasses⟩ := ih s hs
    have hc := canonical hr.1
    have hstep : step (value r.digits) = value s.digits := by simpa only [step, hc] using he
    have hat : FirstHit (value r.digits) (ss.length+1) := by
      apply (first_hit_succ_iff _ _).mpr
      exact ⟨by simpa only [IsOctalPalindrome, hc] using hn, hstep ▸ tailHit⟩
    have hw : (Nat.digits 8 (step^[ss.length+1] (value r.digits))).length ≤ 72 := by
      rwa [Function.iterate_succ_apply, hstep]
    refine ⟨hat, hw, ?_⟩
    intro t hp ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact row_residues r ss.length hr hat hw
    · exact tailClasses t hp (by simpa using hlt)

end OctalDelay
