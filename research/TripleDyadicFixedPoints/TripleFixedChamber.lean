import TripleFixedView

/-! The exact meaning of an odd digit attaining the upper bound in a regular fixed point. -/
namespace TripleFixedChamber
open KaprekarDigits LiftBags OddCutRows OddFixedConsequences DyadicFixedNatural TripleFixedView

theorem neighbors {m n t : ℕ} (reg : regular (2*m) n) (fix : step (2*m+1) n=n)
    (lt : 0 < t) (rt : t+1 < m) :
    let k := count (2*m) n
    let c := excess (2*m) n
    k (2*t+1)=2*c ↔ c ≤ k t ∧ c ≤ k (t+1) ∧ c ≤ k (m-t-1) ∧ c ≤ k (m-t) := by
  let k := count (2*m) n
  let c := excess (2*m) n
  obtain ⟨a,small,low,fold⟩ := rows (by omega) reg fix
  let w := sums (m:ℤ) a c
  have range (i : ℕ) (ip : 0 < i) (ib : i+1 < m) :
      w.count (2*(i:ℤ)+1) ≤ c ∧
      (w.count (2*(i:ℤ)+1)=c ↔ c ≤ k i ∧ c ≤ k (i+1)) := by
    have x : 0 < k i := reg.1 _ (by omega) (by omega)
    have y : 0 < k (i+1) := reg.1 _ (by omega) (by omega)
    have low_i := low i ip (by omega)
    have lo := low (i+1) (by omega) ib
    change k i=_ at low_i
    change k (i+1)=_ at lo
    rw [low_i] at x ⊢
    rw [lo,Nat.cast_add_one] at y ⊢
    exact ⟨DyadicFixedBands.odd_bound small c (by omega),TripleFixedBand.saturated_iff small (by omega) c x y⟩
  let u := m-t-1
  have up : 0 < u := by dsimp [u]; omega
  have ub : u+1 < m := by dsimp [u]; omega
  obtain ⟨p,px⟩ := range t lt rt
  obtain ⟨q,qx⟩ := range u up ub
  have sums := fold (2*t+1) (by omega) (by omega)
  change k (2*t+1)=w.count _+w.count _ at sums
  push_cast at sums
  have edge : 2*(m:ℤ)-(2*(t:ℤ)+1)=2*(u:ℤ)+1 := by dsimp [u]; omega
  rw [edge] at sums
  have next : u+1=m-t := by dsimp [u]; omega
  rw [next] at qx
  change k (2*t+1)=2*c ↔ _
  rw [sums,show w.count (2*(t:ℤ)+1)+w.count (2*(u:ℤ)+1)=2*c ↔
    w.count (2*(t:ℤ)+1)=c ∧ w.count (2*(u:ℤ)+1)=c by omega,px,qx]
  exact and_assoc

theorem odd_test {m n : ℕ} (hm : 3 ≤ m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) :
    let k := count (2*m) n
    let c := excess (2*m) n
    (∀ j : ℕ, 0 < j → j < 2*m → c ≤ k j) ↔
    ∀ t : ℕ, 0 < t → t+1 < m → k (2*t+1)=2*c := by
  let k := count (2*m) n
  let c := excess (2*m) n
  constructor
  · intro all t lt rt
    apply (neighbors reg fix lt rt).mpr
    exact ⟨all t lt (by omega),all (t+1) (by omega) (by omega),
      all (m-t-1) (by omega) (by omega),all (m-t) (by omega) (by omega)⟩
  intro test
  have low (j : ℕ) (jp : 0 < j) (jb : j < m) : c ≤ k j := by
    by_cases room : j+1 < m
    · exact ((neighbors reg fix jp room).mp (test j jp room)).1
    · let t := j-1
      have tl : 0 < t := by dsimp [t]; omega
      have tr : t+1 < m := by dsimp [t]; omega
      have bound := ((neighbors reg fix tl tr).mp (test t tl tr)).2.1
      rwa [show t+1=j by dsimp [t]; omega] at bound
  intro j jp jb
  by_cases l : j < m
  · exact low j jp l
  · by_cases mid : j=m
    · subst j
      have v := (DyadicFixedNatural.rules (by omega) reg fix).central
      omega
    · have val := low (2*m-j) (by omega) (by omega)
      change _ ≤ count (2*m) n (2*m-j) at val
      rwa [symmetric (by omega) reg fix jp jb] at val

end TripleFixedChamber
