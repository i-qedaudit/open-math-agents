import NineFixedCore

/-! Ordered pairs of digit rows and the maximum digit of a fixed core. -/
namespace OddFixedPairs
open KaprekarDigits KaprekarWidth LiftCore LiftBags

theorem rows_peel (m : ℤ) (z : ℕ) {lo hi : Word} (len : lo.length=hi.length)
    (lower : ∀ d∈lo, d ≤ m) (upper : ∀ d∈hi, m < d) :
    Peel (lo++List.replicate z m++hi.reverse) (List.zipWith (fun a b => b-a) lo hi) z := by
  induction lo generalizing hi with
  | nil =>
    have e : hi=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst hi
    simpa using Peel.flat m z
  | cons a xs ih =>
    cases hi with
    | nil => simp at len
    | cons b ys =>
      have ll := lower a (by simp)
      have hh := upper b (by simp)
      have rest := ih (hi:=ys) (by simpa using len)
        (fun d hd => lower d (by simp [hd])) (fun d hd => upper d (by simp [hd]))
      simpa [List.reverse_cons,List.append_assoc] using Peel.wrap a b (by omega) rest

/-- Only central equal pairs contribute copies of the maximum digit. -/
theorem maximum {B : ℤ} (hb : 0 < B) {x : Bag} {g : Word} {z : ℕ}
    (peel : Peel (asc x) g z) (bd : bounded B (asc x)) (fixedCore : advance B x=x) :
    x.count B=z := by
  have range := NineFixedCore.range_of_peel peel bd
  have miss : B∉g := fun h => lt_irrefl B (range _ h).2
  have other : B∉g.map (fun j => B-j) := by
    intro h
    obtain ⟨d,hd,e⟩ := List.mem_map.mp h
    have := (range d hd).1
    omega
  have top := congrArg (Multiset.count B) fixedCore
  change (bag (reduced B (asc x))).count B=x.count B at top
  rw [Multiset.coe_count,reduced_peel hb peel bd] at top
  simpa [List.count_eq_zero.mpr miss,List.count_eq_zero.mpr other] using top.symm

def halves (m : ℤ) (a : Bag) (w c : ℕ) : Bag :=
  a+w • {m}+a.map (fun d => 2*m-d)+c • {2*m}

private theorem sum_const (x : Bag) (f : ℤ → ℤ) (k : ℤ) (h : ∀ d∈x, f d=k) :
    (x.map f).sum=(x.card:ℤ)*k := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have sub := ih (fun d hd => h d (by simp [hd]))
    simp [ha,sub]
    ring

/-- At the cut above the middle label, the two reflected halves cancel. -/
theorem imbalance {m : ℤ} (hm : 1 ≤ m) {a : Bag} (small : ∀ d∈a, 1 ≤ d ∧ d < m) (w c : ℕ) :
    ((asc (halves m a w c)).map (side (m+1))).sum=(c:ℤ)-w := by
  let cut := side (m+1)
  have lo : (a.map cut).sum= -(a.card:ℤ) := by
    rw [sum_const a cut (-1) (by
      intro j hj
      have := (small j hj).2
      simp [cut,side,show j < m+1 by omega])]
    ring
  have hi : ((a.map (fun j => 2*m-j)).map cut).sum=(a.card:ℤ) := by
    rw [Multiset.map_map,sum_const a _ 1 (by
      intro j hj
      have := (small j hj).2
      simp [cut,side,show ¬(2*m-j < m+1) by omega])]
    ring
  have id := congrArg (fun x : Bag => (x.map cut).sum) (bag_asc (halves m a w c))
  change ((asc (halves m a w c)).map cut).sum=((halves m a w c).map cut).sum at id
  rw [id]
  simp only [halves,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_nsmul,Multiset.sum_singleton,lo,hi]
  simp [cut,side,show ¬(2*m < m+1) by omega]
  ring

end OddFixedPairs
