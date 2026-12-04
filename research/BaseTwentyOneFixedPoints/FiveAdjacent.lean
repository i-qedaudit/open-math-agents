import OddAdjacentFixed
import TripleFixedCoverage

/-! Every regular fixed point in base 5·2^(v+1)+1 satisfies the adjacent-run hypothesis. -/
namespace FiveAdjacent
open KaprekarDigits LiftCore LiftBags OddCutRows OddFixedConsequences DyadicFixedNatural TripleFixedView OddAdjacentLevels

theorem cover {v n : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n)
    {a : Bag} (agree : ∀ j : ℕ, 0 < j → j < 2^v*5 → count (2*(2^v*5)) n j=a.count (j:ℤ)) :
    covered (2^v*5) (excess (2*(2^v*5)) n) a := by
  let m := 2^v*5
  let k := count (2*m) n
  let c := excess (2*m) n
  have mult : m%5=0 := by simp [m]
  have odd : Odd 5 := by decide
  have tall (j : ℕ) (lo : 0 < j) (hi : j < m) (good : j%5=0 ∨ j%5=2 ∨ j%5=3) : c ≤ k j := by
    rcases good with zero|two|three
    · have a := TripleFixedCoverage.grid odd reg fix lo (by change j < 2*m; omega) (by omega : 5 ∣ j)
      change k j=2*c at a
      omega
    · exact (TripleFixedCoverage.anchored odd reg fix lo
        (by change j+1 < m; omega) (by omega : 5 ∣ 2*j+1)).1
    · have a := (TripleFixedCoverage.anchored odd reg fix (t:=j-1)
        (by omega) (by change j-1+1 < m; omega) (by omega)).2
      simpa only [show j-1+1=j by omega] using a
  intro i bound
  change i < m at bound
  change c ≤ padded m c a i+padded m c a (i+1)
  by_cases zero : i=0
  · simp [zero,padded]
  by_cases last : i+1=m
  · simp [padded,last]
  have pos : 0 < i := by omega
  have nxt : i+1 < m := by omega
  rw [pad_inner c a pos bound,pad_inner c a (by omega) nxt,←agree i pos bound,←agree (i+1) (by omega) nxt]
  change c ≤ k i+k (i+1)
  by_cases good : i%5=0 ∨ i%5=2 ∨ i%5=3
  · have := tall i pos bound good
    omega
  · have := tall (i+1) (by omega) nxt (by omega)
    omega

theorem local_counts {v n : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n) :
    let m := 2^v*5
    let c := excess (2*m) n
    ∃ a : Bag, (∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) ∧
      (∀ j : ℕ, 0 < j → j < m → count (2*m) n j=a.count (j:ℤ)) ∧ covered m c a ∧
      ∀ j : ℕ, 0 < j → j < 2*m → count (2*m) n j=
        level c (padded m c a) j+level c (padded m c a) (2*m-j) := by
  let m := 2^v*5
  let c := excess (2*m) n
  have pow : 0 < 2^v := pow_pos (by decide) _
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨a,small,lo,fold⟩ := rows (m:=m) (by omega) reg fix
  have cov := cover reg fix lo
  refine ⟨a,small,lo,cov,?_⟩
  intro j jp jb
  have left := levels hm small cov jp jb
  have right := levels hm small cov (j:=2*m-j) (by omega) (by omega)
  rw [Nat.cast_sub jb.le,Nat.cast_mul,Nat.cast_ofNat] at right
  have row := fold j jp jb
  rw [Nat.cast_mul,Nat.cast_ofNat] at row
  exact row.trans (congrArg₂ (· + ·) left right)

end FiveAdjacent
