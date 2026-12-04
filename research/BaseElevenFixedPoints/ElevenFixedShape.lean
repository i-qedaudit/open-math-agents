import OddFixedEdges
import TripleFixedChamber

/-! Necessary lower multiplicities for ordinary base-eleven fixed integers. -/
namespace ElevenFixedShape
open KaprekarDigits LiftCore LiftBags OddCutRows DyadicFixedNatural
open OddFixedConsequences TripleFixedView TripleFixedChamber OddFixedEdges

theorem lower_shape {n : ℕ} (reg : regular 10 n) (fix : step 11 n=n) :
    let k := count 10 n
    let c := excess 10 n
    let x := min c (k 4)
    k 1=c+x ∧ k 2=c+k 4-x ∧ k 3=c+x := by
  let k := count 10 n
  let c := excess 10 n
  have edge := first_digit (m:=5) (by decide) reg fix
  change k 1=c+min c (k 4) ∧ c < k 1 at edge
  have mid := (DyadicFixedNatural.rules (m:=5) (by decide) reg fix).central
  have anchor := (neighbors (m:=5) reg fix (t:=2) (by decide) (by decide)).mp mid
  change c ≤ k 2 ∧ c ≤ k 3 ∧ _ at anchor
  obtain ⟨a,sm,lo,fold⟩ := rows (m:=5) (by decide) reg fix
  let w := sums 5 a c
  have low (i : ℕ) (ip : 0 < i) (im : i < 5) : a.count (i:ℤ)=k i := (lo i ip im).symm
  have a1 : a.count 1=k 1 := low 1 (by decide) (by decide)
  have a2 : a.count 2=k 2 := low 2 (by decide) (by decide)
  have a3 : a.count 3=k 3 := low 3 (by decide) (by decide)
  have a4 : a.count 4=k 4 := low 4 (by decide) (by decide)
  have odd₁ := (TripleFixedBand.odd_band (t:=1) sm (by decide) c).1
  change c ≤ min c (a.count 1)+min c (a.count 2) → w.count 3=min c (a.count 1)+min c (a.count 2)-c at odd₁
  have odd₃ := (TripleFixedBand.odd_band (t:=3) sm (by decide) c).1
  change c ≤ min c (a.count 3)+min c (a.count 4) → w.count 7=min c (a.count 3)+min c (a.count 4)-c at odd₃
  have even₂ := (DyadicFixedBands.even_band (i:=2) sm c (by decide)).1
  change c ≤ a.count 2 → w.count 4=a.count 2-c at even₂
  have even₃ := (DyadicFixedBands.even_band (i:=3) sm c (by decide)).1
  change c ≤ a.count 3 → w.count 6=a.count 3-c at even₃
  have f3 : k 3=w.count 3+w.count 7 := fold 3 (by decide) (by decide)
  have f4 : k 4=w.count 4+w.count 6 := fold 4 (by decide) (by decide)
  rw [a1,a2] at odd₁
  rw [a3,a4] at odd₃
  rw [a2] at even₂
  rw [a3] at even₃
  change k 1=c+min c (k 4) ∧ k 2=c+k 4-min c (k 4) ∧ k 3=c+min c (k 4)
  omega

end ElevenFixedShape
