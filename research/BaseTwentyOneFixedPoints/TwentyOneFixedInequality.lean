import TwentyOneFixedInteger

/-! Characterize equation (15) of Kay and Downes-Ward for every regular base-21 fixed integer. -/
namespace TwentyOneFixedInequality
open KaprekarDigits OddFixedConsequences DyadicFixedNatural TripleFixedView
open TwentyOneFixedCore TwentyOneFixedInteger

/-- Total mass on digits from zero to i inclusive. -/
def prefixMass (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => k 0
  | i+1 => prefixMass k i+k (i+1)

/-- A prefix and a disjoint suffix, both including their endpoints, have unequal mass. -/
def inequality (B : ℕ) (k : ℕ → ℕ) := ∀ i t : ℕ, i < t → t ≤ B →
  prefixMass k i≠prefixMass (fun j => k (B-j)) (B-t)

private theorem reflected_sum {B c : ℕ} {k : ℕ → ℕ} (edge : k B=k 0+c)
    (sym : ∀ j : ℕ, 0 < j → j < B → k (B-j)=k j) :
    ∀ i : ℕ, i < B → prefixMass (fun j => k (B-j)) i=prefixMass k i+c := by
  intro i
  induction i with
  | zero => simpa [prefixMass] using fun _ : 0 < B => edge
  | succ i ih =>
    intro hi
    rw [prefixMass,prefixMass,ih (by omega),sym (i+1) (by omega) hi]
    omega

theorem strict_counts {B c : ℕ} {k : ℕ → ℕ} (pos : 0 < c) (edge : k B=k 0+c)
    (sym : ∀ j : ℕ, 0 < j → j < B → k (B-j)=k j)
    (strict : ∀ j : ℕ, 0 < j → j < B → c < k j) : inequality B k := by
  intro i t it tb
  let r := B-t
  have rb : r < B := by dsimp [r]; omega
  rw [reflected_sum edge sym (B-t) rb]
  change prefixMass k i≠prefixMass k r+c
  have mono : Monotone (prefixMass k) := monotone_nat_of_le_succ (fun j => by rw [prefixMass]; omega)
  by_cases before : i ≤ r
  · have := mono before
    omega
  · have q : prefixMass k r+k (r+1) ≤ prefixMass k i := mono (show r+1 ≤ i by omega)
    have := strict (r+1) (by omega) (by omega)
    omega

theorem split_fails {n : ℕ} (reg : regular 20 n) (fix : step 21 n=n)
    (short : count 20 n 4 ≤ excess 20 n) :
    prefixMass (count 20 n) 8=prefixMass (fun j => count 20 n (20-j)) (20-13) := by
  let k := count 20 n
  let c := excess 20 n
  have endval : k 20=k 0+c := by
    have order : k 0 < k 20 := reg.2
    change k 20=k 0+(k 20-k 0)
    omega
  have reflect (j : ℕ) (lo : 0 < j) (hi : j < 20) : k (20-j)=k j :=
    symmetric (m:=10) (by decide) reg fix lo hi
  have eighth := interior reg fix (j:=8) (by decide) (by decide)
  change k 8=k 4+(c-k 4) at eighth
  change k 4 ≤ c at short
  have hit : k 8=c := by omega
  change prefixMass k 8=prefixMass (fun j => k (20-j)) 7
  rw [reflected_sum endval reflect 7 (by decide)]
  exact congrArg (prefixMass k 7+·) hit

theorem fixed_iff {n : ℕ} (reg : regular 20 n) (fix : step 21 n=n) :
    inequality 20 (count 20 n) ↔ excess 20 n < count 20 n 4 := by
  constructor
  · intro h
    by_contra! short
    exact h 8 13 (by decide) (by decide) (split_fails reg fix short)
  · intro more
    let k := count 20 n
    let c := excess 20 n
    have top : k 0 < k 20 := reg.2
    have eq : c=k 20-k 0 := rfl
    apply strict_counts (c:=c) (by omega) (show k 20=k 0+c by omega)
      (fun _ lo hi => symmetric (m:=10) (by decide) reg fix lo hi)
    intro j lo hi
    change c < count 20 n j
    rw [interior reg fix lo hi]
    change c < digitCopies c (k 4) j
    change c < k 4 at more
    interval_cases j <;> simp [digitCopies] <;> omega

end TwentyOneFixedInequality
