import TwentySevenInequality

/-! Recover every fixed integer whose only short lower multiplicities are the fours and eights. -/
namespace TwentySevenFixedRegion
open KaprekarDigits LiftCore LiftBags OddFixedFrame OddFixedConsequences DyadicFixedNatural
open DyadicFixedClassification OddCutRows OddAdjacentLevels TripleFixedView TwentySevenInequality

def region (c : ℕ) (k : ℕ → ℕ) := k 4 < c ∧ k 8 < c ∧
  ∀ j : ℕ, 0 < j → j < 13 → j≠4 → j≠8 → c ≤ k j

private def padK (c : ℕ) (k : ℕ → ℕ) (i : ℕ) := if i=0 ∨ i=13 then c else k i

private theorem folds {n : ℕ} (reg : regular 26 n) (fix : step 27 n=n)
    (inside : region (excess 26 n) (count 26 n)) :
    let k := count 26 n
    let c := excess 26 n
    ∀ j : ℕ, 0 < j → j < 26 → k j=level c (padK c k) j+level c (padK c k) (26-j) := by
  let k := count 26 n
  let c := excess 26 n
  obtain ⟨a,small,ag,fold⟩ := rows (m:=13) (by decide) reg fix
  have same (i : ℕ) (hi : i ≤ 13) : padded 13 c a i=padK c k i := by
    by_cases edge : i=0 ∨ i=13
    · simp [padded,padK,edge]
    · have ok := ag i (by omega) (by omega)
      change k i=a.count (i:ℤ) at ok
      simp [padK,padded,edge,ok]
  have full (i : ℕ) (ib : i ≤ 13) (four : i≠4) (eight : i≠8) : c ≤ padK c k i := by
    by_cases edge : i=0 ∨ i=13
    · simp [padK,edge]
    · rw [padK,if_neg edge]
      exact inside.2.2 i (by omega) (by omega) four eight
  have cov : covered 13 c a := by
    intro i ib
    rw [same i (by omega),same (i+1) (by omega)]
    by_cases short : i=4 ∨ i=8
    · have := full (i+1) (by omega) (by omega) (by omega)
      omega
    · have := full i (by omega) (by omega) (by omega)
      omega
  have eq (j : ℕ) (lo : 0 < j) (hi : j < 26) :
      (sums 13 a c).count (j:ℤ)=level c (padK c k) j := by
    calc (sums 13 a c).count (j:ℤ) = level c (padded 13 c a) j := levels (m:=13) (by decide) small cov lo hi
         _ = _ := by simp only [level,same (j/2) (by omega),same (j/2+1) (by omega)]
  dsimp only
  intro j lo hi
  have l := eq j lo hi
  have r := eq (26-j) (by omega) (by omega)
  rw [Nat.cast_sub hi.le,Nat.cast_ofNat] at r
  exact (fold j lo hi).trans (congrArg₂ (· + ·) l r)

set_option maxHeartbeats 1500000 in
private theorem solve {c : ℕ} {k : ℕ → ℕ} (inside : region c k)
    (eq : ∀ j : ℕ, 0 < j → j < 26 → k j=level c (padK c k) j+level c (padK c k) (26-j)) :
    let p := c-k 4
    let q := c-k 8
    p ≤ q ∧ p+q ≤ c ∧ ∀ j : ℕ, 0 < j → j < 13 → k j=copies c p q j := by
  obtain ⟨short4,short8,tall⟩ := inside
  have h1 := tall 1 (by decide) (by decide) (by decide) (by decide)
  have h2 := tall 2 (by decide) (by decide) (by decide) (by decide)
  have h3 := tall 3 (by decide) (by decide) (by decide) (by decide)
  have h5 := tall 5 (by decide) (by decide) (by decide) (by decide)
  have h6 := tall 6 (by decide) (by decide) (by decide) (by decide)
  have h7 := tall 7 (by decide) (by decide) (by decide) (by decide)
  have h9 := tall 9 (by decide) (by decide) (by decide) (by decide)
  have h10 := tall 10 (by decide) (by decide) (by decide) (by decide)
  have h11 := tall 11 (by decide) (by decide) (by decide) (by decide)
  have h12 := tall 12 (by decide) (by decide) (by decide) (by decide)
  have f1 := eq 1 (by decide) (by decide)
  have f2 := eq 2 (by decide) (by decide)
  have f3 := eq 3 (by decide) (by decide)
  have f4 := eq 4 (by decide) (by decide)
  have f5 := eq 5 (by decide) (by decide)
  have f6 := eq 6 (by decide) (by decide)
  have f7 := eq 7 (by decide) (by decide)
  have f8 := eq 8 (by decide) (by decide)
  have f9 := eq 9 (by decide) (by decide)
  have f10 := eq 10 (by decide) (by decide)
  have f11 := eq 11 (by decide) (by decide)
  have f12 := eq 12 (by decide) (by decide)
  norm_num [level,padK,min_eq_left h1,min_eq_left h2,min_eq_left h3,min_eq_left h5,min_eq_left h6,min_eq_left h7,min_eq_left h9,min_eq_left h10,min_eq_left h11,min_eq_left h12,min_eq_right short4.le,min_eq_right short8.le] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro j lo hi
  interval_cases j <;> simp only [copies] <;> omega

theorem lower_shape {n : ℕ} (reg : regular 26 n) (fix : step 27 n=n)
    (inside : region (excess 26 n) (count 26 n)) :
    let k := count 26 n
    let c := excess 26 n
    let p := c-k 4
    let q := c-k 8
    p ≤ q ∧ p+q ≤ c ∧ ∀ j : ℕ, 0 < j → j < 13 → k j=copies c p q j :=
  solve inside (folds reg fix inside)

theorem member_region {s c p q : ℕ} (hs : 0 < s) (hp : 0 < p) (pq : p ≤ q) (bound : p+q ≤ c) :
    region c (count 26 (number27 s c p q)) := by
  have h (j : ℕ) (lo : 0 < j) (hi : j < 13) :
      count 26 (number27 s c p q) j=copies c p q j := by
    simpa [lo.ne',show j≠26 by omega] using digit hs hp pq bound j (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [h 4 (by decide) (by decide)]
    change c-p < c
    omega
  · rw [h 8 (by decide) (by decide)]
    change c-q < c
    omega
  · intro j lo hi ne4 ne8
    rw [h j lo hi]
    interval_cases j <;> simp [copies] <;> omega

end TwentySevenFixedRegion
