import FiveAdjacent
import OddFixedPrefix

/-! Cumulative ties are exactly single lower digits of multiplicity c in the five-dyadic bases. -/
namespace OddPartInequality
open KaprekarDigits OddFixedConsequences DyadicFixedNatural TripleFixedView
open TwentyOneFixedInequality OddFixedPrefix

theorem five_tall {v n j : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n)
    (lo : 0 < j) (hi : j < 2^v*5) (good : j%5=0 ∨ j%5=2 ∨ j%5=3) :
    excess (2*(2^v*5)) n ≤ count (2*(2^v*5)) n j := by
  let m := 2^v*5
  have mult : m%5=0 := by simp [m]
  change j < m at hi
  have odd : Odd 5 := by decide
  rcases good with zero|two|three
  · have a := TripleFixedCoverage.grid odd reg fix lo (by change j < 2*m; omega) (by omega : 5 ∣ j)
    omega
  · exact (TripleFixedCoverage.anchored odd reg fix lo (by change j+1 < m; omega)
      (by omega : 5 ∣ 2*j+1)).1
  · have a := (TripleFixedCoverage.anchored odd reg fix (t:=j-1) (by omega)
        (by change j-1+1 < m; omega) (by omega)).2
    simpa only [show j-1+1=j by omega] using a

theorem five {v n : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n) :
    let m := 2^v*5
    let k := count (2*m) n
    let c := excess (2*m) n
    inequality (2*m) k ↔ ∀ j : ℕ, 0 < j → j < m → k j≠c := by
  let m := 2^v*5
  let k := count (2*m) n
  let c := excess (2*m) n
  have mp : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (by decide)
  apply (fixed_lower (m:=m) mp reg fix).trans
  apply strict_pairs
  intro j lo hi
  have pos (i : ℕ) (ip : 0 < i) (ib : i < m) : 0 < k i :=
    reg.1 (i:ℤ) (by omega) (by change (i:ℤ) ≤ ((2*m:ℕ):ℤ); omega)
  have x := pos j lo (by omega)
  have y := pos (j+1) (by omega) hi
  by_cases good : j%5=0 ∨ j%5=2 ∨ j%5=3
  · have h : c ≤ k j := five_tall reg fix lo (by omega) good
    change c < k j+k (j+1)
    omega
  · have h : c ≤ k (j+1) := five_tall reg fix (by omega) hi (by omega)
    change c < k j+k (j+1)
    omega

theorem tall_iff {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n)
    (lower : ∀ j : ℕ, 0 < j → j < m → excess (2*m) n ≤ count (2*m) n j) :
    inequality (2*m) (count (2*m) n) ↔
      ∀ j : ℕ, 0 < j → j < m → excess (2*m) n < count (2*m) n j := by
  have pairs (j : ℕ) (lo : 0 < j) (hi : j+1 < m) :
      excess (2*m) n < count (2*m) n j+count (2*m) n (j+1) := by
    have first := lower j lo (by omega)
    have pos : 0 < count (2*m) n (j+1) :=
      reg.1 ((j+1:ℕ):ℤ) (by omega) (by omega)
    omega
  have first := fixed_lower hm reg fix
  dsimp only at first
  rw [first,strict_pairs pairs]
  constructor
  · intro h j jp jb
    have := lower j jp jb
    have := h j jp jb
    omega
  · intro h j jp jb
    exact (h j jp jb).ne'

theorem tall_all {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n)
    (lower : ∀ j : ℕ, 0 < j → j < m → excess (2*m) n ≤ count (2*m) n j) :
    inequality (2*m) (count (2*m) n) ↔
      ∀ j : ℕ, 0 < j → j < 2*m → excess (2*m) n < count (2*m) n j := by
  rw [tall_iff hm reg fix lower]
  constructor
  · intro strict j jp jb
    obtain before|atmid|after := lt_trichotomy j m
    · exact strict j jp before
    · subst j
      have mid := (rules hm reg fix).central
      have ends : count (2*m) n 0 < count (2*m) n (2*m) := reg.2
      change count (2*m) n m=2*excess (2*m) n at mid
      unfold excess at *
      omega
    · rw [←symmetric hm reg fix jp jb]
      exact strict _ (by omega) (by omega)
  · intro all j jp jm
    exact all j jp (by omega)

theorem unit_excess {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n)
    (unit : excess (2*m) n=1) :
    inequality (2*m) (count (2*m) n) ↔ ∀ j : ℕ, 0 < j → j < m → 2 ≤ count (2*m) n j := by
  have low (j : ℕ) (lo : 0 < j) (hi : j < m) : excess (2*m) n ≤ count (2*m) n j := by
    rw [unit]
    exact reg.1 (j:ℤ) (by omega) (by omega)
  simpa only [unit,Nat.lt_iff_add_one_le] using tall_iff hm reg fix low

end OddPartInequality
