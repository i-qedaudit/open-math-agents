import TripleFixedChamber
import DyadicFixedClassification

/-! Every interior digit reaches the maximum-digit excess when the odd part is three. -/
namespace TripleFixedCoverage
open KaprekarDigits OddFixedFrame OddFixedConsequences DyadicFixedNatural TripleFixedView TripleFixedChamber
open DyadicFixedClassification

def top (v : ℕ) := 2^(v+1)*3

theorem grid {v d n j : ℕ} (odd : Odd d) (reg : regular (2*(2^v*d)) n)
    (fix : step (2*(2^v*d)+1) n=n) (jp : 0 < j) (jb : j < 2*(2^v*d)) (div : d ∣ j) :
    count (2*(2^v*d)) n j=2*excess (2*(2^v*d)) n := by
  obtain ⟨u,eq⟩ := div
  have same : u*d=j := by rw [eq,Nat.mul_comm]
  have bound : u*d < (2*2^v)*d := by simpa only [same,Nat.mul_assoc] using jb
  have positive : 0 < u := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
  rw [←same]
  exact subgroup_digit odd reg fix positive (Nat.lt_of_mul_lt_mul_right bound)

theorem anchored {v d n t : ℕ} (odd : Odd d) (reg : regular (2*(2^v*d)) n)
    (fix : step (2*(2^v*d)+1) n=n) (lt : 0 < t) (rt : t+1 < 2^v*d) (div : d ∣ 2*t+1) :
    let k := count (2*(2^v*d)) n
    let c := excess (2*(2^v*d)) n
    c ≤ k t ∧ c ≤ k (t+1) :=
  let h := (neighbors reg fix lt rt).mp (grid odd reg fix (by omega) (by omega) div)
  ⟨h.1,h.2.1⟩

theorem covered (v : ℕ) {n : ℕ} (reg : regular (top v) n) (fix : step (top v+1) n=n)
    {j : ℕ} (jp : 0 < j) (jb : j < top v) : excess (top v) n ≤ count (top v) n j := by
  let m := 2^v*3
  have form : top v=2*m := by dsimp [top,m]; rw [pow_succ']; ring
  rw [form] at reg fix jb ⊢
  have three : Odd 3 := by decide
  have low (i : ℕ) (ip : 0 < i) (ib : i < m) : excess (2*m) n ≤ count (2*m) n i := by
    by_cases z : 3 ∣ i
    · have eq := grid three reg fix ip (by omega) z
      change count (2*m) n i=2*excess (2*m) n at eq
      omega
    · by_cases r : i%3=1
      · have room : i+1 < m := by dsimp [m] at ib ⊢; omega
        exact (anchored three reg fix ip room (by omega)).1
      · let t := i-1
        have lt : 0 < t := by dsimp [t]; omega
        have rt : t+1 < m := by dsimp [t]; omega
        have di : 3 ∣ 2*t+1 := by dsimp [t]; omega
        have eq := (anchored three reg fix lt rt di).2
        rwa [show t+1=i by dsimp [t]; omega] at eq
  by_cases near : j < m
  · exact low j jp near
  · by_cases mid : j=m
    · subst j
      have eq := (DyadicFixedNatural.rules (by omega) reg fix).central
      omega
    · have h := low (2*m-j) (by omega) (by omega)
      rwa [symmetric (by omega) reg fix jp jb] at h

theorem chamber (v : ℕ) {s c n : ℕ} (idx : index (top v) s c n) (fix : step (top v+1) n=n) :
    countsAtLeast (top v) s c n := by
  have ex : excess (top v) n=c := by unfold excess; rw [idx.2.1,idx.2.2]; omega
  refine ⟨by simpa [count] using idx.2.1,idx.2.2,?_⟩
  intro d dl dh
  have eq := covered v idx.1 fix (j:=d.toNat) (by omega) (by omega)
  simpa only [ex,count,Int.toNat_of_nonneg (by omega : 0 ≤ d)] using eq

end TripleFixedCoverage
