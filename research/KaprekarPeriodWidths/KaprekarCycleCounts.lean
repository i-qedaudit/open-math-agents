import KaprekarPeriodWidths
import Mathlib.Data.List.TakeWhile

/-! Count distinct cycles, with cyclic rotation identified, at each digit length. -/
namespace KaprekarCycleCounts
open KaprekarDigits KaprekarWidth KaprekarNatural KaprekarHistogramPeriods KaprekarPeriodWidths
open Set Function

def cycles (b k w : ℕ) : Set (Cycle ℕ) := periodicOrbit (step b) '' points b k w

theorem finite_points {b : ℕ} (hb : 2≤b) (k w : ℕ) : (points b k w).Finite :=
  (at_width hb k w).finite_iff_finite.mpr (fiber b k w ▸ finite_fiber b k w)

theorem width_nonincreasing {b : ℕ} (hb : 2≤b) (x j : ℕ) :
    (b.digits ((step b)^[j] x)).length ≤ (b.digits x).length := by
  have one (n : ℕ) : (b.digits (step b n)).length ≤ (b.digits n).length := by
    have bound := List.length_dropWhile_le (· == (0:ℤ)) (fixed b (digits b n)).reverse
    have size (m : ℕ) : (digits b m).length=(b.digits m).length := List.length_map _
    rw [← size, natural_step hb,← size n]
    simpa [ordinary,trim] using bound
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (one _).trans ih

theorem orbit_width {b : ℕ} (hb : 2≤b) {x : ℕ} (hx : x∈periodicPts (step b)) (j : ℕ) :
    (b.digits ((step b)^[j] x)).length=(b.digits x).length := by
  let p := minimalPeriod (step b) x
  have hp : 0<p := minimalPeriod_pos_of_mem_periodicPts hx
  have modle := (Nat.mod_lt j hp).le
  have rev : (step b)^[p-j%p] ((step b)^[j] x)=x := by
    have md : (step b)^[j%p] x=(step b)^[j] x := iterate_mod_minimalPeriod_eq
    rw [← md,← Function.iterate_add_apply,Nat.sub_add_cancel modle]
    exact isPeriodicPt_minimalPeriod _ _
  have lower := width_nonincreasing hb ((step b)^[j] x) (p-j%p)
  rw [rev] at lower
  exact (width_nonincreasing hb x j).antisymm lower

private theorem periodic {b k w x : ℕ} (hx : x∈points b k w) : x∈periodicPts (step b) :=
  minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [hx.1]; omega)

theorem count_orbits {A : Type*} (F : A → A) (P : Set A) (hp : P.Finite) (k : ℕ)
    (period : ∀ x ∈ P, minimalPeriod F x=k+1) (stable : ∀ x ∈ P, ∀ j, F^[j] x∈P) :
    P.ncard=(periodicOrbit F '' P).ncard*(k+1) := by
  classical
  let C := periodicOrbit F '' P
  have hc : C.Finite := hp.image (periodicOrbit F)
  have cyclic (x : A) (hx : x∈P) : x∈periodicPts F :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [period x hx]; omega)
  have fibers (c : Cycle A) (hc' : c∈C) :
      (hp.toFinset.filter fun y => periodicOrbit F y=c).card=k+1 := by
    obtain ⟨x,hx,rfl⟩ := hc'
    have px := cyclic x hx
    have per := period x hx
    have eq : (hp.toFinset.filter fun y => periodicOrbit F y=periodicOrbit F x) =
        (Finset.range (k+1)).image (fun j => F^[j] x) := by
      ext y
      simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Finset.mem_image,Finset.mem_range]
      constructor
      · rintro ⟨hy,orb⟩
        have mem := self_mem_periodicOrbit (cyclic y hy)
        change y∈periodicOrbit F y at mem
        rw [orb,periodicOrbit_def,Cycle.mem_coe_iff,List.mem_map,per] at mem
        simpa only [List.mem_range] using mem
      · rintro ⟨j,_,rfl⟩
        exact ⟨stable x hx j,periodicOrbit_apply_iterate_eq px j⟩
    rw [eq,Finset.card_image_of_injOn,Finset.card_range]
    intro u hu v hv equal
    apply iterate_injOn_Iio_minimalPeriod (f:=F) (x:=x) _ _ equal
    · simpa [per] using hu
    · simpa [per] using hv
  have maps : (hp.toFinset : Set A).MapsTo (periodicOrbit F) hc.toFinset := by
    intro x hx
    exact hc.mem_toFinset.mpr ⟨x,hp.mem_toFinset.mp hx,rfl⟩
  change P.ncard=C.ncard*(k+1)
  rw [Set.ncard_eq_toFinset_card _ hp,Set.ncard_eq_toFinset_card _ hc,Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ = ∑ _c ∈ hc.toFinset, (k+1) := Finset.sum_congr rfl (fun c he => fibers c (hc.mem_toFinset.mp he))
    _ = _ := by simp

theorem count_cycles {b : ℕ} (hb : 2≤b) (k w : ℕ) :
    (points b k w).ncard = (cycles b k w).ncard * (k+1) := by
  apply count_orbits (step b) (points b k w) (finite_points hb k w) k (fun _ hx => hx.1)
  intro x hx j
  have px := periodic hx
  exact ⟨(minimalPeriod_apply_iterate px j).trans hx.1,(orbit_width hb px j).trans hx.2⟩

end KaprekarCycleCounts
