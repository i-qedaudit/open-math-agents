import Mathlib

/-!
# Longest induced paths in a 13-by-n grid

The max-plus certificate argument is independent of the choice of state space.
The associated paper and two C++ verifiers establish the grid interpretation
and enumerate the finite certificate. The Lean results below cover its
infinite propagation, the finite-transfer algebra, and the arithmetic formula.
-/

namespace GridSnake13

universe u v

def run {S : Type u} (step : S → S) (x : S) : ℕ → S
  | 0 => x
  | n + 1 => step (run step x n)

theorem run_add {S : Type u} (step : S → S) (x : S) (a b : ℕ) :
    run step x (a + b) = run step (run step x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

theorem run_mono {S : Type u} [Preorder S] {step : S → S} (hm : Monotone step)
    {x y : S} (hxy : x ≤ y) (n : ℕ) : run step x n ≤ run step y n := by
  induction n with
  | zero => exact hxy
  | succ n ih => exact hm ih

theorem run_map {S : Type u} {R : Type v} (f : S → S) (g : R → R) (obs : S → R)
    (h : ∀ x, obs (f x) = g (obs x)) (x : S) (n : ℕ) :
    obs (run f x n) = run g (obs x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans (congrArg g ih)

/-- Monotonicity and commutation carry an upper inequality to any later time. -/
theorem upper_step {S : Type u} [Preorder S] {F τ : S → S}
    (hF : Monotone F) (comm : ∀ x, F (τ x) = τ (F x)) {x : S} {a p : ℕ}
    (upper : run F x (a + p) ≤ τ (run F x a)) (r : ℕ) :
    run F x (a + r + p) ≤ τ (run F x (a + r)) := by
  have h := run_mono hF upper r
  rw [← run_add, ← run_map F F τ (fun y => (comm y).symm),
    ← run_add] at h
  simpa only [Nat.add_right_comm a p r] using h

theorem lower_step {S : Type u} [Preorder S] {F τ : S → S}
    (hF : Monotone F) (comm : ∀ x, F (τ x) = τ (F x)) {b : S} {p : ℕ}
    (lower : τ b ≤ run F b p) (r : ℕ) :
    τ (run F b r) ≤ run F b (r + p) := by
  have h := run_mono hF lower r
  rw [← run_map F F τ (fun y => (comm y).symm), ← run_add] at h
  simpa only [Nat.add_comm p r] using h

/-- A retained lower vector and a full upper vector certify a scalar value
at arbitrarily many period repetitions. The residue offset can exceed a period. -/
theorem transfer_certificate {S : Type u} {R : Type v} [Preorder S] [PartialOrder R]
    {F τ : S → S} (hF : Monotone F) (hτ : Monotone τ)
    (comm : ∀ y, F (τ y) = τ (F y)) {x b : S} {a p : ℕ}
    (base : b ≤ run F x a) (upper : run F x (a + p) ≤ τ (run F x a))
    (lower : τ b ≤ run F b p) (obs : S → R) (hobs : Monotone obs)
    (shift : R → R) (map_shift : ∀ y, obs (τ y) = shift (obs y))
    (r : ℕ) (match_at_r : obs (run F b r) = obs (run F x (a + r))) (k : ℕ) :
    obs (run F x (a + r + k * p)) = run shift (obs (run F x (a + r))) k := by
  have up (j : ℕ) : run F x (a + r + j * p) ≤ run τ (run F x (a + r)) j := by
    induction j with
    | zero => simp [run]
    | succ j ih =>
      have h := upper_step hF comm upper (r + j * p)
      simpa only [Nat.succ_mul, Nat.add_assoc, run] using h.trans (hτ (by
        simpa only [Nat.add_assoc] using ih))
  have lo (j : ℕ) : run τ (run F b r) j ≤ run F b (r + j * p) := by
    induction j with
    | zero => simp [run]
    | succ j ih =>
      simpa only [Nat.succ_mul, Nat.add_assoc, run] using
        (hτ ih).trans (lower_step hF comm lower (r + j * p))
  apply le_antisymm
  · exact (hobs (up k)).trans_eq (run_map τ shift obs map_shift _ k)
  · rw [← match_at_r, ← run_map τ shift obs map_shift]
    have h := (lo k).trans (run_mono hF base (r + k * p))
    simpa only [← run_add, Nat.add_assoc] using hobs h

abbrev Score := WithBot ℤ

def translate {I : Type u} (c : ℤ) (v : I → Score) (i : I) : Score :=
  v i + (c : Score)

/-- Each edge stores its neighboring state and the number of cells it contributes. -/
def transfer {I : Type u} {J : Type v} (edges : I → Finset (J × ℕ))
    (v : J → Score) (i : I) : Score :=
  (edges i).sup fun e => v e.1 + ((e.2 : ℤ) : Score)

theorem translate_mono {I : Type u} (c : ℤ) : Monotone (translate (I := I) c) := by
  intro x y h i
  exact add_le_add_left (h i) _

theorem transfer_mono {I : Type u} {J : Type v} (edges : I → Finset (J × ℕ)) :
    Monotone (transfer edges) := by
  intro x y h i
  apply Finset.sup_le
  intro e he
  exact (add_le_add_left (h e.1) _).trans
    (Finset.le_sup (s := edges i) (f := fun t => y t.1 + ((t.2 : ℤ) : Score)) he)

theorem sup_translate {I : Type u} (s : Finset I) (f : I → Score) (c : ℤ) :
    s.sup (fun i => f i + (c : Score)) = s.sup f + (c : Score) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [ih, max_add_add_right]

theorem transfer_translate {I : Type u} {J : Type v} (edges : I → Finset (J × ℕ))
    (c : ℤ) (v : J → Score) :
    transfer edges (translate c v) = translate c (transfer edges v) := by
  funext i
  unfold transfer translate
  simpa only [add_right_comm (v _) (c : Score)] using
    sup_translate (edges i) (fun e => v e.1 + ((e.2 : ℤ) : Score)) c

def area (n : ℕ) : ℕ :=
  if n < 7 then [0, 13, 20, 28, 36, 43, 51][n]! else
    8 * n + 3 + if (n + 2) % 6 < 3 then 1 else 0

theorem area_period {n : ℕ} (hn : 7 ≤ n) : area (n + 6) = area n + 48 := by
  unfold area
  simp only [if_neg (show ¬ n < 7 by omega), if_neg (show ¬ n + 6 < 7 by omega)]
  have hmod : (n + 6 + 2) % 6 = (n + 2) % 6 := by omega
  rw [hmod]
  omega

/-- Once the certificate starts, only the preceding values and the first six
residues at the cutoff need to be evaluated. -/
theorem formula_of_certificate (T : ℕ → ℕ) {a : ℕ} (ha : 7 ≤ a)
    (initial : ∀ n, 1 ≤ n → n < a + 6 → T n = area n)
    (period : ∀ n, a ≤ n → T (n + 6) = T n + 48) {n : ℕ} (hn : 1 ≤ n) :
    T n = area n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < a + 6
    · exact initial n hn hsmall
    · have heq : n = (n - 6) + 6 := by omega
      calc
        T n = T (n - 6) + 48 := heq ▸ period (n - 6) (by omega)
        _ = area (n - 6) + 48 := by rw [ih (n - 6) (by omega) (by omega)]
        _ = area n := by simpa only [← heq] using (area_period (n := n - 6) (by omega)).symm

end GridSnake13
