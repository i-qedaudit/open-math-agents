import KaprekarMultiplicityKernels

/-! Add one multiplicative slot, or one optional unit lift, to a fixed-size class count. -/
namespace KaprekarMultiplicityRecurrence
open Finset KaprekarMultiplicityKernels

theorem split_factor (a f n v : ℕ) :
    count (a+1) f n v=∑ d∈v.divisors, if d-1≤n then count a f (n-(d-1)) (v/d) else 0 := by
  unfold count
  rw [tuples,Finset.sum_biUnion]
  · apply sum_congr rfl
    intro d _
    rw [Finset.sum_image (fun x _ y _ e => List.cons.inj e |>.2)]
    by_cases cap : d-1≤n
    · rw [if_pos cap]
      apply sum_congr rfl
      intro ys _
      change (if d-1+excess ys≤n then (n-(d-1+excess ys)+f).choose f else 0)=_
      rw [show n-(d-1+excess ys)=n-(d-1)-excess ys by omega]
      by_cases ok : excess ys≤n-(d-1)
      · rw [if_pos (by omega),if_pos ok]
      · rw [if_neg (by omega),if_neg ok]
    · rw [if_neg cap]
      apply Finset.sum_eq_zero
      intro ys _
      change (if d-1+excess ys≤n then _ else 0)=0
      rw [if_neg (by omega)]
  · intro d _ e _ ne
    apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u,_,eq⟩ := mem_image.mp hy
    exact ne (List.cons.inj eq).1.symm

theorem no_factors (f n v : ℕ) :
    count 0 f n v=if v=1 then (n+f).choose f else 0 := by
  by_cases e : v=1 <;> simp [count,tuples,e,excess]

/-- Inclusion and exclusion for two possible unit changes in the fiber size. -/
theorem endpoint_shifts (g : ℕ → ℤ) (p l h : ℕ) (hl : l≤1) (hh : h≤1) :
    g (p+l+h)=g p+(l+h:ℕ)*(g (p+1)-g p)+
      (l*h:ℕ)*(g (p+2)-2*g (p+1)+g p) := by
  rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;>
    rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;> norm_num
  ring

end KaprekarMultiplicityRecurrence
