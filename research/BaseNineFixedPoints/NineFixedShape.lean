import NineFixedCore
import NineTable

/-! Symmetry and the central-digit bound for regular fixed points in base nine. -/
namespace NineFixedShape
open KaprekarDigits KaprekarWidth LiftCore LiftBags LiftFamily NineTable

private def allCounts (a b c d e f g h : ℕ) : Bag :=
  a • {1}+b • {2}+c • {3}+d • {4}+e • {5}+f • {6}+g • {7}+h • {8}

private theorem as_counts {x : Bag} (bd : bounded 8 (asc x)) :
    x=allCounts (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 5) (x.count 6) (x.count 7) (x.count 8) := by
  apply Multiset.ext.mpr
  intro j
  by_cases ok : 1≤j ∧ j≤8
  · obtain ⟨h1,h2⟩ := ok
    interval_cases j <;> simp [allCounts,Multiset.count_nsmul]
  · have miss : j∉x := fun h => ok (bd j ((Multiset.mem_sort _).mpr h))
    have nes : j≠1 ∧ j≠2 ∧ j≠3 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 ∧ j≠8 := by omega
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := nes
    simp [allCounts, Multiset.count_eq_zero_of_notMem miss, h1,h2,h3,h4,h5,h6,h7,h8]

theorem symmetry {x : Bag} (bd : bounded 8 (asc x)) (fix : advance 8 x=x) :
    x=profile (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 8) := by
  have s := advance_sym 8 x
  change symmetric 8 (advance 8 x) at s
  rw [fix,symmetric] at s
  have list := as_counts bd
  let a := x.count (1:ℤ)
  let b := x.count (2:ℤ)
  let c := x.count (3:ℤ)
  let d := x.count (4:ℤ)
  let e := x.count (5:ℤ)
  let f := x.count (6:ℤ)
  let g := x.count (7:ℤ)
  let h := x.count (8:ℤ)
  have es : (allCounts a b c d e f g h).map (negDigit 8)=allCounts a b c d e f g h := by
    change x=allCounts a b c d e f g h at list
    exact (congrArg (Multiset.map (negDigit 8)) list.symm).trans (s.trans list)
  have flips : negDigit 8 1=7 ∧ negDigit 8 2=6 ∧ negDigit 8 3=5 ∧ negDigit 8 4=4 ∧ negDigit 8 5=3 ∧ negDigit 8 6=2 ∧ negDigit 8 7=1 ∧ negDigit 8 8=8 := by decide
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8⟩ := flips
  simp only [allCounts,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,f1,f2,f3,f4,f5,f6,f7,f8] at es
  have c1 := congrArg (Multiset.count (1:ℤ)) es
  have c2 := congrArg (Multiset.count (2:ℤ)) es
  have c3 := congrArg (Multiset.count (3:ℤ)) es
  norm_num [Multiset.count_nsmul] at c1 c2 c3
  change x=profile a b c d h
  change x=allCounts a b c d e f g h at list
  rw [c1,c2,c3] at list
  exact list

theorem center_bound {p q r s c : ℕ} (sp : 0 < s) (bd : bounded 8 (asc (profile p q r s c)))
    (fixedCore : advance 8 (profile p q r s c)=profile p q r s c) : 2*c ≤ s := by
  let x := profile p q r s c
  let u := asc x
  obtain ⟨gs,z,peel⟩ := peel_sorted u (asc_order x)
  have range := NineFixedCore.range_of_peel peel bd
  have miss : (8:ℤ)∉gs := fun h => lt_irrefl (8:ℤ) (range _ h).2
  have ncomp : (8:ℤ)∉gs.map (fun d => 8-d) := by
    intro h
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
    have := (range _ hd).1
    omega
  have top := congrArg (Multiset.count (8:ℤ)) fixedCore
  change (bag (reduced 8 u)).count (8:ℤ)=(profile p q r s c).count (8:ℤ) at top
  rw [Multiset.coe_count,reduced_peel (by decide) peel bd] at top
  simp [profile,Multiset.count_nsmul,List.count_eq_zero.mpr miss] at top
  rw [List.count_eq_zero.mpr ncomp,Nat.add_zero] at top
  have balance : (u.map (side 5)).sum=(c:ℤ)-s := by
    have id : bag u=x := bag_asc _
    have sum := congrArg (fun m : Bag => (m.map (side 5)).sum) id
    change (u.map (side 5)).sum=(x.map (side 5)).sum at sum
    rw [sum]
    norm_num [x,profile,side,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,Multiset.sum_nsmul]
    ring
  have cut := peel.middle_le_cut (asc_order x) 5
  rw [balance,top] at cut
  by_cases h : (0:ℤ)≤c-s
  · rw [abs_of_nonneg h] at cut
    omega
  · rw [abs_of_neg (by omega)] at cut
    omega

end NineFixedShape
