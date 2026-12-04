import DyadicFixedTree
import DyadicFixedBands

/-! The two preimages of an even digit and the multiplicities of regular fixed points. -/
namespace DyadicFixedCounts
open LiftCore LiftBags OddFixedPairs OddCutRows DyadicFixedBands DyadicFixedTree

theorem reflected (b d : ℤ) (a : Bag) : (a.map (fun j => b-j)).count d=a.count (b-d) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    simp only [Multiset.map_cons,Multiset.count_cons,ih]
    split_ifs <;> omega

theorem rules {m c : ℕ} (hm : 0 < m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < (m:ℤ))
    (fix : advance (2*(m:ℤ)) (halves m a (2*c) c)=halves m a (2*c) c)
    {k : ℕ → ℕ} (agree : ∀ j : ℕ, 0 < j → j < 2*m → k j=(halves m a (2*c) c).count (j:ℤ))
    (positive : ∀ j : ℕ, 0 < j → j < 2*m → 0 < k j) : Rules m c k := by
  let w := sums (m:ℤ) a c
  have none (d : ℤ) (hd : (m:ℤ) ≤ d) : a.count d=0 :=
    Multiset.count_eq_zero_of_notMem (fun h => (not_lt_of_ge hd) (small _ h).2)
  have low (i : ℕ) (ip : 0 < i) (ib : i < m) : k i=a.count (i:ℤ) := by
    rw [agree i ip (by omega)]
    simp [halves,reflected,show (i:ℤ)≠(m:ℤ) by omega,
      show (i:ℤ)≠2*(m:ℤ) by omega,none _ (by omega : (m:ℤ) ≤ 2*(m:ℤ)-i)]
  have high (i : ℕ) (ip : 0 < i) (ib : i < m) : k (i+m)=a.count ((m:ℤ)-i) := by
    rw [agree (i+m) (by omega) (by omega)]
    simp [halves,reflected,none _ (by omega : (m:ℤ) ≤ (i:ℤ)+m),
      show (i:ℤ)+m≠m by omega,show (i:ℤ)+m≠2*(m:ℤ) by omega,show 2*(m:ℤ)-(i+m)=m-i by ring]
  have pair (j : ℕ) (jp : 0 < j) (jb : j < 2*m) :
      k j=w.count (j:ℤ)+w.count (2*(m:ℤ)-j) := by
    have e := congrArg (Multiset.count (j:ℤ)) (fix.symm.trans (core_step (by omega) small c))
    rw [agree j jp jb]
    simp only [Multiset.count_add,reflected] at e
    simpa [Multiset.count_nsmul,show (j:ℤ)≠2*(m:ℤ) by omega,Multiset.coe_count,w] using e
  have twice (i : ℕ) (ip : 0 < i) (ib : i < m) :
      k (2*i)=w.count (2*(i:ℤ))+w.count (2*((m:ℤ)-i)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,show 2*(m:ℤ)-2*(i:ℤ)=2*(m-i) by ring] using
      pair (2*i) (by omega) (by omega)
  have bounds (i : ℕ) (ip : 0 < i) (ib : i < m) (p : k i ≤ 2*c) (q : k (i+m) ≤ 2*c) :
      (w.count (2*(i:ℤ)) ≤ c ∧ (w.count (2*(i:ℤ))=c → k i=2*c)) ∧
      (w.count (2*((m:ℤ)-i)) ≤ c ∧ (w.count (2*((m:ℤ)-i))=c → k (i+m)=2*c)) := by
    have x := positive i ip (by omega)
    have y := positive (i+m) (by omega) (by omega)
    rw [low i ip ib] at p x ⊢
    rw [high i ip ib] at q y ⊢
    exact ⟨even_cap small (by omega) x p,even_cap small (by omega) y q⟩
  constructor
  · rw [agree m hm (by omega)]
    simp [halves,reflected,Multiset.count_nsmul,none _ le_rfl,show 2*(m:ℤ)-m=m by ring,
      show (m:ℤ)≠2*(m:ℤ) by omega]
  · intro i ib
    have x := odd_bound small c (t:=(i:ℤ)) (by omega)
    have y := odd_bound small c (t:=(m:ℤ)-i-1) (by omega)
    have eq := pair (2*i+1) (by omega) (by omega)
    change w.count _ ≤ c at x y
    push_cast at eq
    rw [show 2*((m:ℤ)-i-1)+1=2*m-(2*i+1) by ring] at y
    omega
  · intro i ip ib big
    by_contra! bad
    obtain ⟨⟨f,_⟩,⟨g,_⟩⟩ := bounds i ip ib bad.1 bad.2
    have := twice i ip ib
    omega
  · intro i ip ib p q eq
    obtain ⟨⟨f,fp⟩,⟨g,gp⟩⟩ := bounds i ip ib p q
    have := twice i ip ib
    exact ⟨fp (by omega),gp (by omega)⟩

end DyadicFixedCounts
