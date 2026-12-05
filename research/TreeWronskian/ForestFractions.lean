import HamiltonPaths
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace TreeWronskian

open Finset
open scoped BigOperators Classical

/-- A forest is either empty or a root with its child forest and its siblings. -/
inductive Forest where
  | nil : Forest
  | cons (children siblings : Forest) : Forest

def vertices : Forest → ℕ
  | .nil => 0
  | .cons cs ss => (vertices cs+1)+vertices ss

/-- Number of linear extensions with parents preceding children. -/
def extensions : Forest → ℕ
  | .nil => 1
  | .cons cs ss => ((vertices cs+1)+vertices ss).choose (vertices cs+1) * extensions cs * extensions ss

/-- Sum of the reciprocal edge products over all bijective labellings. Roots attach to x. -/
noncomputable def forestWeight {K : Type*} [Field K] [DecidableEq K] : Forest → Finset K → K → K
  | .nil, s, _ => if s = ∅ then 1 else 0
  | .cons cs ss, s, x =>
    ∑ u ∈ s.powersetCard (vertices cs+1),
      (∑ a ∈ u, (a-x)⁻¹ * forestWeight cs (u.erase a) a) * forestWeight ss (s \ u) x

/-- On any field the symmetrized edge product depends on the shape through its extensions. -/
theorem forest_sum {K : Type*} [Field K] [DecidableEq K] (f : Forest) (s : Finset K)
    (hs : s.card=vertices f) (x : K) (hx : x ∉ s) :
    forestWeight f s x = (extensions f : K) * (∏ y ∈ s, (y-x))⁻¹ := by
  induction f generalizing s x with
  | nil =>
    obtain rfl := Finset.card_eq_zero.mp (show s.card=0 from hs)
    simp [forestWeight,extensions]
  | cons cs ss hc ht =>
    change s.card=(vertices cs+1)+vertices ss at hs
    unfold forestWeight
    calc
      _ = ∑ _u ∈ s.powersetCard (vertices cs+1),
          (extensions cs : K)*(extensions ss : K)*(∏ y ∈ s, (y-x))⁻¹ := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨hu',hcard⟩ := mem_powersetCard.mp hu
        have hx' : x ∉ u := fun h => hx (hu' h)
        have hcard' : (s \ u).card=vertices ss := by rw [card_sdiff_of_subset hu',hs,hcard]; omega
        have hinner : (∑ a ∈ u, (a-x)⁻¹*forestWeight cs (u.erase a) a) =
            (extensions cs : K) * (∏ b ∈ u, (b-x))⁻¹ := by
          have hn : u.Nonempty := card_pos.mp (hcard ▸ Nat.succ_pos _)
          rw [← Wronskian.root_partial_fractions u hn x hx', Finset.mul_sum]
          refine sum_congr rfl fun a ha => ?_
          rw [hc _ (by rw [card_erase_of_mem ha,hcard]; omega) a (notMem_erase _ _)]
          ring
        rw [hinner,ht _ hcard' x (fun h => hx (mem_sdiff.mp h).1)]
        have he := prod_sdiff (f := fun y => y-x) hu'
        rw [← he, mul_inv_rev]
        ring
      _ = _ := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, hs]
        simp only [extensions,Nat.cast_mul]
        ring

end TreeWronskian
