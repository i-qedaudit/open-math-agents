import CycleTiles

namespace CycleExceptions

open OMA.S_oeis_a401899 FibcycleWords

def hits (e n : ℕ) := (e = 1 ∧ n ∈ [20, 33, 53, 106]) ∨ (e = 2 ∧ n = 32)
instance (e n : ℕ) : Decidable (hits e n) := by unfold hits; infer_instance

def prefixScan (e n : ℕ) (p : Matrix2) (w : List ℕ) : Bool :=
  decide (n < 3 ∨ (p = Matrix2.unit ↔ hits e n)) && match w with
    | [] => true
    | c::cs => prefixScan e (n+1) ((step e c).mul p) cs

theorem prefixScan_sound {e n : ℕ} {p : Matrix2} {w : List ℕ} (h : prefixScan e n p w = true)
    {i : ℕ} (hi : i ≤ w.length) : n+i < 3 ∨
      ((tour e (w.take i)).mul p = Matrix2.unit ↔ hits e (n+i)) := by
  induction w generalizing n p i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    simpa [prefixScan, tour] using h
  | cons c cs ih =>
    rw [prefixScan, Bool.and_eq_true] at h
    cases i with
    | zero => simpa [tour] using of_decide_eq_true h.1
    | succ i =>
      have key := ih h.2 (i:=i) (by simpa using hi)
      simpa only [List.take_succ_cons, tour, Matrix2.mul_assoc, show n+(i+1) = n+1+i by omega] using key

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checked_table : ∀ e : Fin 8, prefixScan (e.val+1) 0 Matrix2.unit (fibStr 12) = true := by
  decide +kernel

theorem finite_hits (e : Fin 8) (n : ℕ) (hn : 3 ≤ n) (hN : n ≤ 267) :
    tour (↑(e.val+1) : ℚ) (fibPrefix n) = Matrix2.unit ↔ hits (e.val+1) n := by
  have len : n ≤ (fibStr 12).length := hN.trans (by rw [fibStr_len]; decide)
  have key := read_prefix (List.take_prefix n (fibStr 12))
  rw [List.length_take_of_le len] at key
  change fibPrefix n = (fibStr 12).take n at key
  have h := prefixScan_sound (checked_table e) len
  rw [key]
  simpa [Nat.not_lt.mpr hn] using h

end CycleExceptions
