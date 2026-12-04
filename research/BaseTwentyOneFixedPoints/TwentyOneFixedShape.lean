import OddFixedEdges
import TripleFixedCoverage

/-! Read every lower digit count of a base-21 regular fixed point from c and the fours. -/
namespace TwentyOneFixedShape
open KaprekarDigits LiftCore LiftBags OddCutRows OddFixedConsequences DyadicFixedNatural
open TripleFixedView TripleFixedChamber TripleFixedCoverage OddFixedEdges

private theorem cancel (c x : ℕ) (h : c ≤ x) : 2*c-c+(x-c)=x := by omega

private theorem capped (c x : ℕ) : min c x+c=2*c-(c-x) := by omega

private theorem recover (c e a : ℕ) (h : c ≤ a) (eq : e=(2*c-(c-e)-c)+(a-c)) : a=e+(c-e) := by omega

theorem lower_shape {n : ℕ} (reg : regular 20 n) (fix : step 21 n=n) :
    let k := count 20 n
    let c := excess 20 n
    let p := c-k 4
    k 1=2*c ∧ k 2=2*c-p ∧ k 3=2*c ∧ k 5=2*c ∧ k 6=2*c-p ∧
      k 7=2*c-p ∧ k 8=k 4+p ∧ k 9=2*c-p := by
  let k := count 20 n
  let c := excess 20 n
  have fifth : k 5=2*c := grid (v:=1) (d:=5) (by decide) reg fix (by decide) (by decide) (by decide)
  have anchor := (neighbors (m:=10) reg fix (t:=2) (by decide) (by decide)).mp fifth
  change c ≤ k 2 ∧ c ≤ k 3 ∧ c ≤ k 7 ∧ c ≤ k 8 at anchor
  have first := first_digit (m:=10) (by decide) reg fix
  change k 1=c+min c (k 9) ∧ c < k 1 at first
  obtain ⟨a,small,lo,fold⟩ := rows (m:=10) (by decide) reg fix
  let w := sums 10 a c
  have odd (t : ℕ) (lt : 0 < t) (rt : t+1 < 10) (bound : c ≤ k t ∨ c ≤ k (t+1)) :
      w.count (2*(t:ℤ)+1)=min c (k t)+min c (k (t+1))-c := by
    have raw := (TripleFixedBand.odd_band (t:=(t:ℤ)) small (by omega) c).1
    have i := lo t lt (by omega)
    have j := lo (t+1) (by omega) rt
    change k t=_ at i
    change k (t+1)=_ at j
    rw [Nat.cast_add_one] at j
    change c ≤ min c (a.count (t:ℤ))+min c (a.count ((t:ℤ)+1)) →
      w.count (2*(t:ℤ)+1)=min c (a.count (t:ℤ))+min c (a.count ((t:ℤ)+1))-c at raw
    rw [← i,← j] at raw
    exact raw (by omega)
  have even (t : ℕ) (lt : 0 < t) (rt : t < 10) (bound : c ≤ k t) :
      w.count (2*(t:ℤ))=k t-c := by
    have raw := (DyadicFixedBands.even_band (i:=(t:ℤ)) small c (by omega)).1
    have eq := lo t lt rt
    change k t=_ at eq
    rw [← eq] at raw
    exact raw bound
  have o1 : w.count 3=min c (k 1)+min c (k 2)-c := odd 1 (by decide) (by decide) (Or.inl first.2.le)
  have o3 : w.count 7=min c (k 3)+min c (k 4)-c := odd 3 (by decide) (by decide) (Or.inl anchor.2.1)
  have o4 : w.count 9=min c (k 4)+min c (k 5)-c := odd 4 (by decide) (by decide) (Or.inr (show c ≤ k 5 by omega))
  have o5 : w.count 11=min c (k 5)+min c (k 6)-c := odd 5 (by decide) (by decide) (Or.inl (show c ≤ k 5 by omega))
  have o6 : w.count 13=min c (k 6)+min c (k 7)-c := odd 6 (by decide) (by decide) (Or.inr anchor.2.2.1)
  have o8 : w.count 17=min c (k 8)+min c (k 9)-c := odd 8 (by decide) (by decide) (Or.inl anchor.2.2.2)
  have f2 : k 2=w.count 2+w.count 18 := fold 2 (by decide) (by decide)
  have f3 : k 3=w.count 3+w.count 17 := fold 3 (by decide) (by decide)
  have f4 : k 4=w.count 4+w.count 16 := fold 4 (by decide) (by decide)
  have f6 : k 6=w.count 6+w.count 14 := fold 6 (by decide) (by decide)
  have f7 : k 7=w.count 7+w.count 13 := fold 7 (by decide) (by decide)
  have f9 : k 9=w.count 9+w.count 11 := fold 9 (by decide) (by decide)
  have q5 : c ≤ k 5 := by omega
  have v3 : w.count 3=c := by simpa [min_eq_left first.2.le,min_eq_left anchor.1] using o1
  have v7 : w.count 7=min c (k 4) := by simpa [min_eq_left anchor.2.1] using o3
  have v9 : w.count 9=min c (k 4) := by simpa [min_eq_left q5] using o4
  have v11 : w.count 11=min c (k 6) := by simpa [min_eq_left q5] using o5
  have v13 : w.count 13=min c (k 6) := by simpa [min_eq_left anchor.2.2.1] using o6
  have agree : k 7=k 9 := by rw [f7,f9,v7,v9,v11,v13]
  have q9 : c ≤ k 9 := agree ▸ anchor.2.2.1
  have k1 : k 1=2*c := by rw [first.1,min_eq_left q9,two_mul]
  have v17 : w.count 17=c := by simpa [min_eq_left anchor.2.2.2,min_eq_left q9] using o8
  have k3 : k 3=2*c := by rw [f3,v3,v17,two_mul]
  have e1 : w.count 2=k 1-c := even 1 (by decide) (by decide) first.2.le
  have e2 : w.count 4=k 2-c := even 2 (by decide) (by decide) anchor.1
  have e3 : w.count 6=k 3-c := even 3 (by decide) (by decide) anchor.2.1
  have e7 : w.count 14=k 7-c := even 7 (by decide) (by decide) anchor.2.2.1
  have e8 : w.count 16=k 8-c := even 8 (by decide) (by decide) anchor.2.2.2
  have e9 : w.count 18=k 9-c := even 9 (by decide) (by decide) q9
  have k6 : k 6=k 7 := by rw [f6,e3,e7,k3,cancel _ _ anchor.2.2.1]
  have q6 : c ≤ k 6 := k6 ▸ anchor.2.2.1
  have k9 : k 9=2*c-(c-k 4) := by rw [f9,v9,v11,min_eq_left q6,capped]
  have eq2 : k 2=k 9 := by rw [f2,e1,e9,k1,cancel _ _ q9]
  have eq4 : k 4=(2*c-(c-k 4)-c)+(k 8-c) := by
    calc k 4 = (k 2-c)+(k 8-c) := by rw [f4,e2,e8]
         _ = _ := by rw [eq2,k9]
  exact ⟨k1,eq2.trans k9,k3,fifth,k6.trans (agree.trans k9),agree.trans k9,
    recover _ _ _ anchor.2.2.2 eq4,k9⟩

end TwentyOneFixedShape
