import SixFoldTotals
import SixFoldRules

/-! Black cells and Down clues as sums over the actual column masks. -/
namespace SixFoldWeights
open SixFoldColumns SixFoldWords SixFoldState SixFoldTotals SixFoldArcs SixFoldSteps SixFoldRules
open SixFoldPaths SixFoldBridge SixRowIntervals SixRowConnectivity
open Finset
open WeakGrid (transpose)

theorem ink_total (m : ℕ) : ink m=total (fun i => BlackBands.black (m.testBit i)) := by
  rw [ink,countP_eq]
  apply total_congr
  intro i _
  cases m.testBit i <;> rfl

theorem board_ink (w : List ℕ) : BlackLower.cells 6 w.length (grid w)=(w.map ink).sum := by
  rw [BlackLower.cells,sum_comm,←sum_word w ink]
  apply sum_congr rfl
  intro j _
  simp only [read_cell,total_range,ink_total]

theorem reflected_sum (f : ℕ → ℕ) (same : ∀ m<64,f (rotate m)=f m) (l : List ℕ) (bound : ∀ m ∈ l,m<64) :
    ((right l).map f).sum=(l.map f).sum := by
  simp only [right,List.map_map,List.map_reverse,List.sum_reverse]
  apply congrArg List.sum
  exact List.map_congr_left (fun m hm => same m (bound m hm))

theorem folded_sum (f : ℕ → ℕ) (same : ∀ m<64,f (rotate m)=f m) (l : List ℕ) (bound : ∀ m ∈ l,m<64)
    (o : Bool) (m : ℕ) : ((folded o l m).map f).sum=2*(l.map f).sum+(if o then f m else 0) := by
  simp only [folded,List.map_append,List.sum_append,reflected_sum f same l bound]
  cases o <;> simp [middle] <;> omega

theorem black_pairs (l : List ℕ) (o : Bool) (m : ℕ) (bound : ∀ a ∈ l,a<64) (cs : m ∈ options o) :
    BlackLower.cells 6 (folded o l m).length (grid (folded o l m))=2*pairs o m l := by
  have reflectInk : ∀ z : Fin 64,ink (rotate z)=ink z := by decide +kernel
  rw [board_ink,folded_sum ink (fun a h => reflectInk ⟨a,h⟩) l bound]
  unfold pairs closeInk
  cases o with
  | false => simp
  | true =>
    simp only [if_true]
    have even : ink m=2*(ink m/2) := by
      simp [options] at cs
      rcases cs with rfl|rfl|rfl <;> decide
    omega

theorem down_clues (w : List ℕ) (bound : ∀ m ∈ w,m<64) (cols : columnRules w) :
    RectGrid.rowScore w.length 6 (transpose (grid w))=down w := by
  rw [RectGrid.rowScore,down,←sum_word]
  apply sum_congr rfl
  intro j hj
  have jw := mem_range.mp hj
  have h : readMask w j<64 := by simp [readMask,jw,bound _ (List.getElem_mem jw)]
  rw [count_iff _ (cols j jw)]
  change (if live (column (grid w) j) then 1 else 0)=used (readMask w j)
  rw [col_eq]
  have admissible : allowed (readMask w j) := by simpa [readMask,jw] using (columns w bound).mp cols w[j] (List.getElem_mem jw)
  have tab : ∀ m : Fin 64,allowed m → (if live (paint m) then 1 else 0)=used m := by unfold allowed; decide +kernel
  exact tab ⟨_,h⟩ admissible

theorem folded_down (l : List ℕ) (o : Bool) (m : ℕ) (bounds : ∀ a ∈ l,a<64) (cs : m ∈ options o)
    (cols : columnRules (folded o l m)) :
    RectGrid.rowScore (folded o l m).length 6 (transpose (grid (folded o l m)))=2*down l+(if o then used m else 0) := by
  have reflectUsed : ∀ z : Fin 64,used (rotate z)=used z := by decide +kernel
  rw [down_clues _ (all_small l o m bounds cs) cols]
  exact folded_sum _ (fun a h => reflectUsed ⟨a,h⟩) l bounds o m

end SixFoldWeights
