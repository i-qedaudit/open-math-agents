import CycleThrough8000
import CycleFirstMultiples

open OMA.S_oeis_a401899 CycleExceptions Module

example (n : ℕ) (hn : 3 ≤ n) :
    {r : ℝ | (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0}.ncard + 1 = n ↔
      n = 33 ∨ n = 53 ∨ n = 106 := by
  simpa [a] using deficit_one n hn

example (n : ℕ) (hn : 3 ≤ n) (q : ℚ) :
    finrank ℝ (Module.End.eigenspace (lap n).mulVecLin (q : ℝ)) = 2 ↔
      (q = 1 ∧ (n = 20 ∨ n = 33 ∨ n = 53 ∨ n = 106)) ∨ (q = 2 ∧ n = 32) := by
  simpa using rational_double n hn q

example (n : ℕ) (hlo : 400 < n) (hhi : n ≤ 8000) :
    {r : ℝ | (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0}.ncard =
      if n ∈ [576, 932, 1508, 2440, 3948, 6388] then 3 * (n / 4) else n := by
  simpa [a, highFamily] using through_8000 hlo hhi

example (k d : ℕ) (hk : 4 ≤ k) (hd : 1 ≤ d) (hD : d ≤ 3) :
    {r : ℝ | (lap (d * Nat.fib k) -
      r • (1 : Matrix (Fin (d * Nat.fib k)) (Fin (d * Nat.fib k)) ℝ)).det = 0}.ncard = d * Nat.fib k := by
  simpa [a] using CycleFirstMultiples.first_three k hk d hd hD
