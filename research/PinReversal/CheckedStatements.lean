import PinnedExact

open Equiv Finset MvPolynomial PinnedReversal TreeWronskian TreeWronskian.ParentTree
open scoped BigOperators Classical

example (d : List ℕ) (q : ℕ) (hs : d.sum+1=2*q) (ho : (d.map (·%2)).sum%4=3) :
    (∑ σ : Perm (Fin (d.reverse.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk q (armStarts d.reverse) (fun i => (σ i).val) 0 : ℤ))=0 :=
  reading_sum_zero d q hs ho

example (d : List ℕ) (q : ℕ) (hs : d.sum+1=2*q) (ho : (d.map (·%2)).sum%4=3) :
    (orderedVand ((spiderTree (armStarts d)).position
      (X : Fin d.sum → MvPolynomial (Fin d.sum) ℤ))).coeff (Wronskian.uniform q)=0 :=
  spider_coefficient_zero d q hs ho

example (q : ℕ) (w : List ℕ) (hw : ∀ e ∈ w, e≤2*q) (h t : ℕ) :
    wordWeight q w h t*(h+q).descFactorial q =
      wordWeight q ((w.map (fun e => 2*q-e)).reverse) t h*(t+q).descFactorial q :=
  reverse_balance q w hw h t
