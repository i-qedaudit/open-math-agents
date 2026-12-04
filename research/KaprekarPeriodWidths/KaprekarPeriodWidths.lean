import KaprekarSemilinearGraph
import KaprekarHistogramPeriods
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

/-! Widths and Presburger counts for every base and every prescribed least period. -/
namespace KaprekarPeriodWidths
open KaprekarHistograms KaprekarHistogramPeriods KaprekarSemilinearGraph KaprekarDigits
open Set Function FirstOrder Language

def points (b k w : ℕ) : Set ℕ := {n | minimalPeriod (step b) n=k+1 ∧ (b.digits n).length=w}

theorem strata_of_graph {b : ℕ} {f : Hist b → Hist b} (hg : IsSemilinearSet (SemilinearReturnWidths.graph f)) (k : ℕ) :
    IsSemilinearSet {h | minimalPeriod f h=k+1} := by
  have same : {h | minimalPeriod f h=k+1} =
      SemilinearReturnWidths.firstReturn (SemilinearReturnWidths.graph f) k := by
    ext h; exact (SemilinearReturnWidths.firstReturn_graph _ k h).symm
  exact same ▸ SemilinearReturnWidths.firstReturn_semilinear hg k

theorem strata_semilinear {b : ℕ} (hb : 2≤b) (k : ℕ) :
    IsSemilinearSet {h | minimalPeriod (advance b) h=k+1} := strata_of_graph (graph_semilinear hb) k

theorem support {b : ℕ} (hb : 2≤b) (k : ℕ) : ∃ N, ∃ T>0, ∀ w≥N,
    (points b k w).Nonempty ↔ (points b k (w+T)).Nonempty := by
  have eq (w : ℕ) : (points b k w).Nonempty ↔
      ∃ h, minimalPeriod (advance b) h=k+1 ∧ width b h=w := by
    have bij := at_width hb k w
    constructor
    · rintro ⟨n,hn⟩; exact ⟨encode b n,bij.1 hn⟩
    · rintro ⟨h,hh⟩; obtain ⟨n,hn,_⟩ := bij.2.2 hh; exact ⟨n,hn⟩
  simpa only [eq] using SemilinearReturnWidths.minimalPeriod_widths (graph_semilinear hb) k (width b)

private def tail (b : ℕ) : (Fin (b+1) → ℕ) →+ Hist b where
  toFun v i := v i.succ
  map_zero' := rfl
  map_add' _ _ := rfl

private def head (b : ℕ) : (Fin (b+1) → ℕ) →+ ℕ where
  toFun v := v 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate zero is the width parameter; the remaining coordinates count digits. -/
def slicesFor {b : ℕ} (f : Hist b → Hist b) (k : ℕ) : Set (Fin (b+1) → ℕ) :=
  {v | minimalPeriod f (tail b v)=k+1 ∧ width b (tail b v)=head b v}

abbrev slices (b k : ℕ) := slicesFor (advance b) k

theorem definable_of_graph {b : ℕ} {f : Hist b → Hist b} (hg : IsSemilinearSet (SemilinearReturnWidths.graph f)) (k : ℕ) :
    (∅ : Set ℕ).Definable presburger (slicesFor f k) := by
  have sum_eq : IsSemilinearSet {v | width b (tail b v)=head b v} := by
    simpa only [zero_add,AddMonoidHom.comp_apply] using
      isSemilinearSet_setOfPred_eq (0:ℕ) 0 ((width b).comp (tail b)) (head b)
  exact (((strata_of_graph hg k).preimage (tail b)).inter sum_eq).definable

theorem definable_slices {b : ℕ} (hb : 2≤b) (k : ℕ) :
    (∅ : Set ℕ).Definable presburger (slices b k) := definable_of_graph (graph_semilinear hb) k

theorem fiber_for {b : ℕ} (f : Hist b → Hist b) (k w : ℕ) : {h : Hist b | Fin.cons w h∈slicesFor f k} =
    {h | minimalPeriod f h=k+1 ∧ width b h=w} := by
  ext h
  have eq : tail b (Fin.cons w h)=h := by funext i; simp [tail]
  simp [slicesFor,eq,head]

theorem fiber (b k w : ℕ) : {h : Hist b | Fin.cons w h∈slices b k} =
    {h | minimalPeriod (advance b) h=k+1 ∧ width b h=w} := fiber_for _ k w

theorem finite_fiber_for {b : ℕ} (f : Hist b → Hist b) (k w : ℕ) :
    {h : Hist b | Fin.cons w h∈slicesFor f k}.Finite := by
  rw [fiber_for]
  refine (Set.Finite.pi' (t:=fun _ : Fin b => Set.Iic w) (fun _ => Set.finite_Iic _)).subset ?_
  intro h hh i
  have bound : h i ≤ ∑ j, h j := Finset.single_le_sum (fun j _ => Nat.zero_le (h j)) (Finset.mem_univ i)
  exact bound.trans (le_of_eq hh.2)

theorem finite_fiber (b k w : ℕ) : {h : Hist b | Fin.cons w h∈slices b k}.Finite :=
  finite_fiber_for _ k w

theorem count (b k w : ℕ) (hb : 2≤b) :
    (points b k w).ncard = {h : Hist b | Fin.cons w h∈slices b k}.ncard := by
  rw [fiber]
  exact (at_width hb k w).ncard_eq

/-- Every period-by-width counting function is a finite-fiber Presburger count. -/
theorem presburger_count {b : ℕ} (hb : 2≤b) (k : ℕ) :
    ∃ s : Set (Fin (b+1) → ℕ), (∅ : Set ℕ).Definable presburger s ∧
      ∀ w, {h : Hist b | Fin.cons w h∈s}.Finite ∧
        (points b k w).ncard = {h : Hist b | Fin.cons w h∈s}.ncard :=
  ⟨slices b k,definable_slices hb k,fun w => ⟨finite_fiber b k w,count b k w hb⟩⟩

end KaprekarPeriodWidths
