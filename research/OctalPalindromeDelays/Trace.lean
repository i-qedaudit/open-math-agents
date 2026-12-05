import Residue

namespace OctalDelay
open OMA.S_oeis_a306599

theorem first_hit_succ_iff (n t : ℕ) :
    FirstHit n (t+1) ↔ ¬ IsOctalPalindrome n ∧ FirstHit (step n) t := by
  constructor
  · rintro ⟨atEnd, before⟩
    refine ⟨before 0 (by omega), ?_, ?_⟩
    · simpa only [Function.iterate_succ_apply] using atEnd
    · intro j hj
      simpa only [Function.iterate_succ_apply] using before (j+1) (by omega)
  · rintro ⟨h0, atEnd, before⟩
    refine ⟨?_, ?_⟩
    · simpa only [Function.iterate_succ_apply] using atEnd
    · intro j hj
      cases j with
      | zero => exact h0
      | succ j => simpa only [Function.iterate_succ_apply] using before j (by omega)

theorem first_hit_tail (n t k : ℕ) (hk : k ≤ t) (h : FirstHit n t) :
    FirstHit (step^[k] n) (t-k) := by
  induction k generalizing n t with
  | zero => simpa
  | succ k ih =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [Function.iterate_succ_apply]
    simpa only [Nat.succ_sub_succ_eq_sub] using ih (step n) s (by omega) ((first_hit_succ_iff n s).mp h).2

/-- Certify the words directly. Digits are stored low to high, as in Mathlib. -/
def good (x : List ℕ) : Bool :=
  x.all (· < 8) && x.getLast? != some 0

theorem canonical {x : List ℕ} (hx : good x = true) :
    Nat.digits 8 (Nat.ofDigits 8 x) = x := by
  have h : (∀ d ∈ x, d < 8) ∧ x.getLast? ≠ some 0 := by simpa [good] using hx
  apply Nat.digits_ofDigits _ (by decide) _ h.1
  intro hne heq
  exact h.2 (by rw [List.getLast?_eq_getLast_of_ne_nil hne, heq])

def checkTrace : List (List ℕ) → Bool
  | [] => false
  | [x] => good x && x.reverse == x
  | x :: y :: ys =>
    good x && x.reverse != x &&
      Nat.ofDigits 8 x + Nat.ofDigits 8 x.reverse == Nat.ofDigits 8 y &&
      checkTrace (y :: ys)

theorem checkTrace_sound (x : List ℕ) (xs : List (List ℕ))
    (h : checkTrace (x::xs) = true) : FirstHit (Nat.ofDigits 8 x) xs.length := by
  induction xs generalizing x with
  | nil =>
    have hh : good x = true ∧ x.reverse = x := by simpa [checkTrace] using h
    constructor
    · simpa [IsOctalPalindrome, canonical hh.1] using hh.2
    · simp
  | cons y ys ih =>
    have hh : ((good x = true ∧ x.reverse ≠ x) ∧
        Nat.ofDigits 8 x + Nat.ofDigits 8 x.reverse = Nat.ofDigits 8 y) ∧
        checkTrace (y::ys) = true := by simpa [checkTrace] using h
    rw [List.length_cons, first_hit_succ_iff]
    have hc := canonical hh.1.1.1
    constructor
    · simpa [IsOctalPalindrome, hc] using hh.1.1.2
    · have he : step (Nat.ofDigits 8 x) = Nat.ofDigits 8 y := by
        simpa [step, hc] using hh.1.2
      rw [he]
      exact ih y hh.2

end OctalDelay
