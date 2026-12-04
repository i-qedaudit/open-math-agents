import KaprekarMultiplicityWidths

/-! Fixed-width subtraction, allowing leading zeroes, for all bases and periods. -/
namespace PaddedKaprekarPeriods
open KaprekarHistograms KaprekarIntervalWords KaprekarSemilinearGraph KaprekarWidth
open SemilinearFiberThresholds KaprekarPeriodWidths Set Function FirstOrder Language

abbrev Word (b : ℕ) := {v : List ℤ // valid b v}
def transform {b : ℕ} (hb : 2≤b) (v : Word b) : Word b := ⟨fixed b v.1,fixed_valid (by exact_mod_cast hb) _⟩
def encode {b : ℕ} (v : Word b) := hist b v.1
def decode {b : ℕ} (hb : 2≤b) (h : Hist b) : Word b := transform hb ⟨spell h,valid_spell h⟩

theorem bijection {b : ℕ} (hb : 2≤b) (k : ℕ) :
    Set.BijOn (encode (b:=b)) {v | minimalPeriod (transform hb) v=k+1}
      {h | minimalPeriod (paddedAdvance b) h=k+1} := by
  have f : decode hb ∘ encode=transform hb := by
    funext v
    exact Subtype.ext (same_fixed (valid_spell _) v.2 (hist_spell _))
  have g : encode ∘ decode hb=paddedAdvance b := rfl
  simpa only [f,g] using KaprekarHistogramPeriods.transfer (encode (b:=b)) (decode hb) (k:=k)

def points {b : ℕ} (hb : 2≤b) (k w : ℕ) : Set (Word b) :=
  {v | minimalPeriod (transform hb) v=k+1 ∧ v.1.length=w}
def cycles {b : ℕ} (hb : 2≤b) (k w : ℕ) :=
  periodicOrbit (transform hb) '' points hb k w

theorem at_width {b : ℕ} (hb : 2≤b) (k w : ℕ) :
    Set.BijOn (encode (b:=b)) (points hb k w)
      {h | minimalPeriod (paddedAdvance b) h=k+1 ∧ width b h=w} := by
  obtain ⟨a,i,s⟩ := bijection hb k
  refine ⟨fun v hv => ⟨a hv.1,(width_hist v.2).trans hv.2⟩,
    fun _ h _ j e => i h.1 j.1 e,?_⟩
  intro h hh
  obtain ⟨v,hv,rfl⟩ := s hh.1
  exact ⟨v,⟨hv,(width_hist v.2).symm.trans hh.2⟩,rfl⟩

theorem presburger_count {b : ℕ} (hb : 2≤b) (k : ℕ) :
    ∃ s : Set (Fin (b+1) → ℕ), (∅ : Set ℕ).Definable presburger s ∧
      ∀ w, {h : Hist b | Fin.cons w h∈s}.Finite ∧
        (points hb k w).ncard = {h : Hist b | Fin.cons w h∈s}.ncard := by
  refine ⟨slicesFor (paddedAdvance b) k,definable_of_graph (padded_graph_semilinear hb) k,fun w =>
    ⟨finite_fiber_for _ k w,?_⟩⟩
  rw [fiber_for]
  exact (at_width hb k w).ncard_eq

theorem count_cycles {b : ℕ} (hb : 2≤b) (k w : ℕ) :
    (points hb k w).ncard=(cycles hb k w).ncard*(k+1) := by
  have finite := (at_width hb k w).finite_iff_finite.mpr
    (fiber_for (paddedAdvance b) k w ▸ finite_fiber_for _ k w)
  apply KaprekarCycleCounts.count_orbits _ _ finite k (fun _ hv => hv.1)
  intro v hv j
  have periodic : v∈periodicPts (transform hb) :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [hv.1]; omega)
  refine ⟨(minimalPeriod_apply_iterate periodic j).trans hv.1,?_⟩
  induction j with
  | zero => exact hv.2
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (fixed_length _ _).trans ih

theorem cycle_multiplicities {b : ℕ} (hb : 2≤b) (k q : ℕ) :
    IsSemilinearSet {w | q≤(cycles hb k w).ncard} ∧
    IsSemilinearSet {w | (cycles hb k w).ncard=q} := by
  let s : Set (Hist b) := {h | minimalPeriod (paddedAdvance b) h=k+1}
  have hs : IsSemilinearSet s := strata_of_graph (padded_graph_semilinear hb) k
  have bounded (w : ℕ) : {h ∈ s | width b h=w}.Finite := fiber_for _ k w ▸ finite_fiber_for _ k w
  have same (w : ℕ) : {h ∈ s | width b h=w}.ncard=(cycles hb k w).ncard*(k+1) :=
    (at_width hb k w).ncard_eq.symm.trans (count_cycles hb k w)
  simpa only [same,Nat.mul_le_mul_right_iff (Nat.succ_pos k),Nat.mul_left_inj (Nat.succ_ne_zero k)] using
    And.intro (at_least hs (width b) bounded (q*(k+1))) (exactly hs (width b) bounded (q*(k+1)))

theorem exact_widths {b : ℕ} (hb : 2≤b) (k q : ℕ) : ∃ N, ∃ T>0, ∀ w≥N,
    (cycles hb k w).ncard=q ↔ (cycles hb k (w+T)).ncard=q :=
  Nat.isSemilinearSet_iff_ultimately_periodic.mp (cycle_multiplicities hb k q).2

theorem at_least_widths {b : ℕ} (hb : 2≤b) (k q : ℕ) : ∃ N, ∃ T>0, ∀ w≥N,
    q≤(cycles hb k w).ncard ↔ q≤(cycles hb k (w+T)).ncard :=
  Nat.isSemilinearSet_iff_ultimately_periodic.mp (cycle_multiplicities hb k q).1

end PaddedKaprekarPeriods
