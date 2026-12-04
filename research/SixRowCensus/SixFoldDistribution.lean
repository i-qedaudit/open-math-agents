import SixFoldBuckets
import SixFoldTrends

/-! Read a translated affine histogram as an exact distribution on crossword pictures. -/
namespace SixFoldDistribution
open SixFoldStats SixFoldTrends SixFoldBuckets SixFoldTable SixFoldSymmetry
open CrosswordRigidity FerlandBounds Finset

structure Distribution (n a b k : ℕ) (p d : Histogram) : Prop where
  greatest : IsGreatest (scores 6 n) a
  pictures : Nat.card (winners 6 n)=p.sum+k*d.sum
  buckets : ∀ j, Nat.card {g : Picture 6 n // g ∈ winners 6 n ∧ blackSquares g=2*j}=
    slide b (fun i => coefficient p i+k*coefficient d i) j
  even : ∀ g ∈ winners 6 n,∃ j,blackSquares g=2*j

theorem sum_coeff (p : Histogram) (n : ℕ) (bound : p.length ≤ n) :
    (∑ i ∈ range n,coefficient p i)=p.sum := by
  induction p generalizing n with
  | nil => simp [coefficient]
  | cons a p ih =>
    obtain ⟨n,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by simp at bound; omega⟩
    rw [sum_range_succ']
    change (∑ i ∈ range n,coefficient p i)+a=a+p.sum
    rw [ih n (by simpa using bound),Nat.add_comm]

theorem sum_slide (f : ℕ → ℕ) (b n : ℕ) :
    (∑ i ∈ range (b+n),slide b f i)=∑ i ∈ range n,f i := by
  rw [sum_range_add]
  have small : (∑ i ∈ range b,slide b f i)=0 := sum_eq_zero (fun i h => by simp [slide,mem_range.mp h])
  rw [small,Nat.zero_add]
  apply sum_congr rfl
  intro i _
  simp [slide]

theorem from_weight {o : Bool} {t a b k : ℕ} {p d : Histogram}
    (best : IsGreatest (scores 6 (width o t)) a) (heightEq : height (start o t)=a+1)
    (hist : weight (start o t)=slide b (fun i => coefficient p i+k*coefficient d i)) :
    Distribution (width o t) a b k p d := by
  refine ⟨best,?_,fun j => (black_count best heightEq j).trans (congrFun hist j),fun _ h => all_even h⟩
  obtain ⟨N,large,eq⟩ := total_as_sum best heightEq (b+max p.length d.length)
  obtain ⟨z,len⟩ : ∃ z,N=b+z := ⟨N-b,by omega⟩
  rw [eq,hist,len,sum_slide,sum_add_distrib,←mul_sum,sum_coeff p z (by omega),sum_coeff d z (by omega)]

theorem from_literal {o : Bool} {t a b : ℕ} {p : Histogram} (best : IsGreatest (scores 6 (width o t)) a)
    (byWidth : start o t=some (a,pad b p)) : Distribution (width o t) a b 0 p [] := by
  apply from_weight best (by rw [byWidth]; rfl)
  funext j
  simpa [byWidth,slide,weight] using coefficient_pad b p j

theorem support {n a b k : ℕ} {p d : Histogram} (dist : Distribution n a b k p d)
    (positive : ∀ c ∈ p,0<c) (lengths : d.length ≤ p.length) (v : ℕ) :
    (∃ g ∈ winners 6 n,blackSquares g=v) ↔ ∃ j<p.length,v=2*(b+j) := by
  classical
  have exists_iff (j : ℕ) : (∃ g ∈ winners 6 n,blackSquares g=2*j) ↔
      0<slide b (fun i => coefficient p i+k*coefficient d i) j := by
    rw [← dist.buckets,Nat.card_eq_fintype_card,Fintype.card_pos_iff]
    exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h,e⟩⟩,fun ⟨⟨g,h,e⟩⟩ => ⟨g,h,e⟩⟩
  constructor
  · rintro ⟨g,h,eq⟩
    obtain ⟨j,ink⟩ := dist.even g h
    have pos := (exists_iff j).mp ⟨g,h,ink⟩
    have low : b ≤ j := by by_contra! bad; simp [slide,bad] at pos
    have hi : j-b<p.length := by
      by_contra! bad
      have bad' : d.length ≤ j-b := by omega
      simp [slide,show ¬j<b by omega,coefficient,List.getElem?_eq_none bad,List.getElem?_eq_none bad'] at pos
    exact ⟨j-b,hi,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    apply (exists_iff (b+j)).mpr
    have c : 0<coefficient p j := by simpa [coefficient,hj] using positive p[j] (List.getElem_mem hj)
    simp [slide]
    omega

end SixFoldDistribution
