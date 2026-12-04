import OddPartInequality

/-! All odd digit multiplicities reach the excess, in every base 5·2^r+1. -/
namespace FiveOddCounts
open KaprekarDigits LiftBags OddFixedConsequences DyadicFixedNatural TripleFixedView OddAdjacentLevels
open OddPartInequality

def cap (m c : ℕ) (k : ℕ → ℕ) (i : ℕ) := if i=0 ∨ i=m then c else min c (k i)

theorem odd_formula {v n : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n) :
    let m := 2^v*5
    let k := count (2*m) n
    let c := excess (2*m) n
    let x := cap m c k
    ∀ t : ℕ, t < m → k (2*t+1)=(x t+x (t+1)-c)+(x (m-t-1)+x (m-t)-c) := by
  let m := 2^v*5
  let k := count (2*m) n
  let c := excess (2*m) n
  let x := cap m c k
  obtain ⟨a,_,lo,_,fold⟩ := FiveAdjacent.local_counts reg fix
  have capped (i : ℕ) (ib : i ≤ m) : min c (padded m c a i)=x i := by
    by_cases edge : i=0 ∨ i=m
    · simp [x,cap,padded,edge]
    · have h := lo i (by omega) (by change i < m; omega)
      change k i=_ at h
      simp [x,cap,padded,edge,h]
  have row (t : ℕ) (tb : t < m) : level c (padded m c a) (2*t+1)=x t+x (t+1)-c := by
    simp [level,show (2*t+1)%2=1 by omega,show (2*t+1)/2=t by omega,capped t tb.le,capped (t+1) tb]
  dsimp only
  intro t tb
  change t < m at tb
  change k (2*t+1)=(x t+x (t+1)-c)+(x (m-t-1)+x (m-t)-c)
  have h := fold (2*t+1) (by omega) (by change 2*t+1 < 2*m; omega)
  change k (2*t+1)=level c (padded m c a) (2*t+1)+level c (padded m c a) (2*m-(2*t+1)) at h
  rwa [show 2*m-(2*t+1)=2*(m-t-1)+1 by omega,row t tb,row (m-t-1) (by omega),
    show m-t-1+1=m-t by omega] at h

theorem odd_lower {v n : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n)
    {i : ℕ} (bound : 2*i+1 < 2^v*5) : excess (2*(2^v*5)) n ≤ count (2*(2^v*5)) n (2*i+1) := by
  let m := 2^v*5
  let k := count (2*m) n
  let c := excess (2*m) n
  let x := cap m c k
  change 2*i+1 < m at bound
  change c ≤ k (2*i+1)
  have mm : m%5=0 := by simp [m]
  have tall (j : ℕ) (jp : 0 < j) (jb : j < m) (res : j%5=0 ∨ j%5=2 ∨ j%5=3) : c ≤ k j :=
    five_tall reg fix jp jb res
  have full (j : ℕ) (jb : j ≤ m) (res : j%5=0 ∨ j%5=2 ∨ j%5=3) : x j=c := by
    by_cases ed : j=0 ∨ j=m
    · simp [x,cap,ed]
    · simp [x,cap,ed,min_eq_left (tall j (by omega) (by omega) res)]
  have row := odd_formula reg fix
  change ∀ t : ℕ, t < m → k (2*t+1)=(x t+x (t+1)-c)+(x (m-t-1)+x (m-t)-c) at row
  have same (t : ℕ) (tb : t+2 ≤ m) (res : t%5=0 ∨ t%5=3) : k (2*t+1)=k (2*(t+1)+1) := by
    rw [row t (by omega),row (t+1) (by omega)]
    rw [full t (by omega) (by omega),full (t+1+1) (by omega) (by omega),
      full (m-t) (by omega) (by omega),full (m-(t+1)-1) (by omega) (by omega),
      show m-(t+1)=m-t-1 by omega]
    omega
  by_cases z : i%5=0
  · rw [same i (by omega) (Or.inl z)]
    exact tall _ (by omega) (by omega) (by omega)
  by_cases four : i%5=4
  · have h := same (i-1) (by omega) (Or.inr (by omega))
    rw [show i-1+1=i by omega] at h
    rw [←h]
    exact tall _ (by omega) (by omega) (by omega)
  exact tall _ (by omega) bound (by omega)

theorem odd_digits {v n j : ℕ} (reg : regular (2*(2^v*5)) n) (fix : step (2*(2^v*5)+1) n=n)
    (odd : j%2=1) (bound : j < 2*(2^v*5)) : excess (2*(2^v*5)) n ≤ count (2*(2^v*5)) n j := by
  let m := 2^v*5
  let k := count (2*m) n
  let c := excess (2*m) n
  change j < 2*m at bound
  change c ≤ k j
  have low (d : ℕ) (db : d < m) (par : d%2=1) : c ≤ k d := by
    rw [show d=2*(d/2)+1 by omega]
    exact odd_lower reg fix (by change 2*(d/2)+1 < m; omega)
  have mp : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (by decide)
  obtain left|rfl|right := lt_trichotomy j m
  · exact low j left odd
  · have h : k m=2*c := (rules (m:=m) (by omega) reg fix).central
    omega
  · have eq : k (2*m-j)=k j := symmetric mp reg fix (by omega) bound
    rw [←eq]
    exact low _ (by omega) (by omega)

end FiveOddCounts
