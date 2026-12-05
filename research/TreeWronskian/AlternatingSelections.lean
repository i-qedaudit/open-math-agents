import Mathlib

namespace TreeWronskian

open Finset
open scoped BigOperators Classical

def altSelections (n k : ℕ) : ℤ := ∑ s ∈ (range n).powersetCard k, ∏ i ∈ s, (-1 : ℤ)^i

theorem altSelections_zero (n : ℕ) : altSelections n 0=1 := by simp [altSelections,powersetCard_zero]

theorem altSelections_empty (k : ℕ) : altSelections 0 (k+1)=0 := by
  have h : (range 0).powersetCard (k+1)=∅ := eq_empty_iff_forall_notMem.mpr fun s hs => by
    have hg := card_le_card (mem_powersetCard.mp hs).1
    rw [(mem_powersetCard.mp hs).2,card_range] at hg
    omega
  simp only [altSelections,h,sum_empty]

theorem altSelections_step (n k : ℕ) :
    altSelections (n+1) (k+1)=altSelections n (k+1)+(-1 : ℤ)^n*altSelections n k := by
  have hn {k : ℕ} {s : Finset ℕ} (hs : s ∈ (range n).powersetCard k) : n ∉ s :=
    fun h => (notMem_range_self (n:=n)) ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint ((range n).powersetCard (k+1)) (((range n).powersetCard k).image (insert n)) := by
    apply disjoint_left.mpr
    rintro s hs hg
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact hn hs (mem_insert_self ..)
  have hi : Set.InjOn (insert n) (↑((range n).powersetCard k) : Set (Finset ℕ)) := by
    intro s hs t ht h
    simpa [erase_insert (hn hs),erase_insert (hn ht)] using congrArg (fun x : Finset ℕ => x.erase n) h
  unfold altSelections
  rw [range_add_one,powersetCard_succ_insert (notMem_range_self) k,sum_union hd,sum_image hi,mul_sum]
  congr 1
  exact sum_congr rfl fun s hs => prod_insert (hn hs)

theorem altSelections_two (n k : ℕ) :
    altSelections (2*n+2) (k+2)=altSelections (2*n) (k+2)-altSelections (2*n) k := by
  rw [altSelections_step (2*n+1) (k+1),altSelections_step (2*n) (k+1),altSelections_step (2*n) k]
  simp only [pow_succ,(even_two_mul n).neg_one_pow,one_mul]
  ring

theorem altSelections_one (n : ℕ) : altSelections (2*n) 1=0 := by
  induction n with
  | zero => exact altSelections_empty 0
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,altSelections_step (2*n+1) 0,altSelections_step (2*n) 0,
        ih,altSelections_zero,altSelections_zero,pow_succ,(even_two_mul n).neg_one_pow]
    norm_num

theorem altSelections_even (n k : ℕ) : altSelections (2*n) (2*k)=(-1 : ℤ)^k*n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [altSelections_zero]
    | succ k => simp [Nat.mul_succ,altSelections_empty]
  | succ n ih =>
    cases k with
    | zero => simp [altSelections_zero]
    | succ k =>
      rw [show 2*(n+1)=2*n+2 by omega,show 2*(k+1)=2*k+2 by omega,altSelections_two n (2*k),
        ←show 2*(k+1)=2*k+2 by omega,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem altSelections_odd (n k : ℕ) : altSelections (2*n) (2*k+1)=0 := by
  induction n generalizing k with
  | zero => exact altSelections_empty _
  | succ n ih =>
    cases k with
    | zero => simpa using altSelections_one (n+1)
    | succ k =>
      rw [show 2*(n+1)=2*n+2 by omega,show 2*(k+1)+1=(2*k+1)+2 by omega,altSelections_two,
        ←show 2*(k+1)+1=(2*k+1)+2 by omega,ih,ih,sub_zero]

theorem altSelections_odd_even (n k : ℕ) : altSelections (2*n+1) (2*k)=(-1 : ℤ)^k*n.choose k := by
  cases k with
  | zero => simp [altSelections_zero]
  | succ k =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega,altSelections_step,altSelections_odd,mul_zero,add_zero,
      ←show 2*(k+1)=(2*k+1)+1 by omega,altSelections_even]

theorem altSelections_odd_odd (n k : ℕ) : altSelections (2*n+1) (2*k+1)=(-1 : ℤ)^k*n.choose k := by
  rw [altSelections_step,altSelections_odd,(even_two_mul n).neg_one_pow,one_mul,zero_add,altSelections_even]

end TreeWronskian
