import NineHomogeneousCore
import NineEvenCandidates

/-! A bounded transient test suffices to show that every coordinate of a periodic core is even. -/
namespace NineEvenDescent
open NineWidthCore NineEvenCandidates NineHomogeneousCore NineArithmeticStep NinePeriodicCensus
open RegularCycleCore PeriodicCoreFrame KaprekarDigits

theorem recover {r : Row} (even : evenRow r) : dilate 2 (divide 2 r)=r := by
  rcases r with ⟨a,b,c,d,t⟩
  rcases even with ⟨h1,h2,h3,h4,h5⟩
  dsimp only at *
  dsimp [dilate,divide]
  congr 1 <;> omega

theorem half_injective {r y : Row} (eq : dilate 2 r=dilate 2 y) : r=y := by
  cases r
  cases y
  simpa [dilate] using eq

theorem stays_even {r y : Row} (ev : evenRow r) (next : edge r=some y) : evenRow y := by
  rw [←recover ev,edge_dilate (by decide)] at next
  cases h : edge (divide 2 r) with
  | none => simp [h] at next
  | some z =>
    simp only [h,Option.map_some,Option.some.injEq] at next
    rw [←next]
    simp [evenRow,dilate]

theorem middle {r y : Row} (next : edge r=some y) : y.mid%2=0 := by
  simp only [edge] at next
  split at next
  · obtain rfl := Option.some.inj next
    dsimp [project]
    omega
  · contradiction

theorem regular_edge {n : ℕ} (cycle : RegularCycle 8 n) : edge (row n)=some (row (step 9 n)) :=
  (edge_eq _).trans (step_at cycle)

theorem mid_at {n : ℕ} (cycle : RegularCycle 8 n) : (row n).mid%2=0 := by
  obtain ⟨k,pos,ret⟩ := cycle.1
  have back : step 9 ((step 9)^[k-1] n)=n := by
    rw [←Function.iterate_succ_apply' (step 9) (k-1) n,show (k-1).succ=k by omega]
    exact ret
  have last := middle (regular_edge (at_iterate cycle (k-1)))
  rw [back] at last
  exact last

theorem periodic_even (cert : ∀ r : Row, positive r → r.mid%2=0 → r.top%2=0 →
    mass r≤66 → clears 6 r=true) {n : ℕ} (cycle : RegularCycle 8 n)
    (ev : mass (row n)%2=0) (bound : mass (row n)≤66) : evenRow (row n) := by
  let x := fun j : ℕ => row ((step 9)^[j] n)
  have edges (j : ℕ) : edge (x j)=some (x (j+1)) := by
    dsimp only [x]
    rw [Function.iterate_succ_apply']
    exact regular_edge (at_iterate cycle j)
  have pos := positive_at cycle
  have mid := mid_at cycle
  have top : (row n).top%2=0 := by
    unfold mass at ev
    omega
  have checked := cert (row n) pos mid top bound
  obtain ⟨k,kp,ret⟩ := cycle.1
  by_contra uneven
  have never (j : ℕ) : ¬ evenRow (x j) := by
    intro yes
    have future (t : ℕ) : evenRow (x (j+t)) := by
      induction t with
      | zero => exact yes
      | succ t ih => exact stays_even ih (edges (j+t))
    have le : j≤k*j := Nat.le_mul_of_pos_left j kp
    have back := future (k*j-j)
    rw [show j+(k*j-j)=k*j by omega] at back
    change evenRow (row ((step 9)^[k*j] n)) at back
    rw [(ret.mul_const j).eq] at back
    exact uneven back
  have fails (fuel j : ℕ) : clears fuel (x j)=false := by
    induction fuel generalizing j with
    | zero => simp [clears,never j]
    | succ k ih => simp only [clears,if_neg (never j),edges j,ih (j+1)]
  have no := fails 6 0
  change clears 6 (row n)=false at no
  rw [checked] at no
  contradiction

end NineEvenDescent
