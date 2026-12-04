import KaprekarMomentCapped
import KaprekarSlotCounts

/-! Sum a product of frequency powers over multisets with bounded size. -/
namespace KaprekarMomentBags
open Finset Finset.HasAntidiagonal KaprekarSlotCounts KaprekarMomentBasis

private abbrev Row := Σ _ : ℕ × ℕ, Multiset ℕ
private def appendBin (x : ℕ) (r : Row) := Multiset.replicate r.1.1 x + r.2

private theorem split_last (lo q n : ℕ) (f : Multiset ℕ → ℕ) :
    (∑ p ∈ choices lo (q+1) n, f p) =
      ∑ z ∈ antidiagonal n, ∑ p ∈ choices lo q z.2, f (Multiset.replicate z.1 (lo+q)+p) := by
  let x := lo+q
  let rows : Finset Row := (antidiagonal n).sigma fun z => choices lo q z.2
  have inside (a : Row) (ha : a∈rows) : a.1.1+a.1.2=n ∧
      (∀ j∈a.2, lo≤j ∧ j<x) ∧ a.2.card≤a.1.2 := by
    obtain ⟨zz,pp⟩ := mem_sigma.mp ha
    exact ⟨mem_antidiagonal.mp zz,(mem_choices ..).mp pp⟩
  have recover (a : Row) (ha : a∈rows) : (appendBin x a).count x=a.1.1 := by
    have hx : x∉a.2 := fun h => (lt_irrefl _ ((inside a ha).2.1 x h).2)
    simp [appendBin,Multiset.count_eq_zero.mpr hx]
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun a _ => appendBin x a)
  · intro a ha
    obtain ⟨sum,rng,cap⟩ := inside a ha
    apply (mem_choices ..).mpr
    constructor
    · intro j hj
      rcases Multiset.mem_add.mp hj with first|last
      · have e := Multiset.eq_of_mem_replicate first
        unfold x at *; omega
      · have := rng j last
        unfold x at *; omega
    · simp only [appendBin,Multiset.card_add,Multiset.card_replicate]; omega
  · intro a ha b hb eq
    have u := (recover a ha).symm.trans ((congrArg (Multiset.count x) eq).trans (recover b hb))
    have va := (inside a ha).1
    have vb := (inside b hb).1
    rcases a with ⟨⟨i,j⟩,p⟩
    rcases b with ⟨⟨k,l⟩,t⟩
    change i=k at u
    change i+j=n at va
    change k+l=n at vb
    subst k
    have v : j=l := by omega
    subst l
    exact congrArg (fun z : Multiset ℕ => (⟨(i,j),z⟩ : Row)) (add_left_cancel eq)
  · intro p hp
    obtain ⟨rng,cap⟩ := (mem_choices ..).mp hp
    let t := p.filter (·≠x)
    have eq : Multiset.replicate (p.count x) x+t=p := by
      rw [← Multiset.filter_eq']
      exact Multiset.filter_add_not _ _
    have size := congrArg Multiset.card eq
    simp only [Multiset.card_add,Multiset.card_replicate] at size
    refine ⟨⟨(p.count x,n-p.count x),t⟩,mem_sigma.mpr ⟨mem_antidiagonal.mpr (by change p.count x+(n-p.count x)=n; omega),(mem_choices ..).mpr ⟨?_,by change t.card≤n-p.count x; omega⟩⟩,eq⟩
    intro j hj
    obtain ⟨inP,ne⟩ := Multiset.mem_filter.mp hj
    have bounds := rng j inP
    unfold x at ne; omega
  · intros; rfl

def powers (e : ℕ → ℕ) (lo : ℕ) : ℕ → List ℕ
  | 0 => []
  | q+1 => powers e lo q ++ [e (lo+q)]

def mass (e : ℕ → ℕ) (lo q : ℕ) (p : Multiset ℕ) :=
  ∏ j ∈ range q, (p.count (lo+j)+1)^e (lo+j)

private theorem total_append (xs ys : List ℕ) (f : ℕ → ℕ) :
    total (xs++ys) f = total ys (total xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons t ts ih => exact ih (addBin t f)

theorem occupancy_sum (e : ℕ → ℕ) (lo q n : ℕ) :
    (∑ p ∈ choices lo q n, mass e lo q p) = binomialSum (powers e lo q) 0 0 n := by
  rw [← capped_moment]
  induction q generalizing n with
  | zero => simp [choices,mass,powers,total]
  | succ q ih =>
    rw [powers,total_append,split_last]
    change _ = ∑ z ∈ antidiagonal n, (z.1+1)^e (lo+q)*total (powers e lo q) (fun _ => 1) z.2
    apply sum_congr rfl
    intro z _
    rw [← ih z.2,Finset.mul_sum]
    apply sum_congr rfl
    intro p hp
    have rng := ((mem_choices ..).mp hp).1
    have none : lo+q∉p := fun hp => lt_irrefl _ (rng _ hp).2
    unfold mass
    rw [Finset.prod_range_succ]
    simp only [Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr none,
      Nat.add_zero]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [Multiset.count_replicate,show q≠j by have := mem_range.mp hj; omega]

end KaprekarMomentBags
