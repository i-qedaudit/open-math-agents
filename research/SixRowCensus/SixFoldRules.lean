import SixFoldCenter
import SixFoldBridge

/-! A folded word represents an admissible crossword exactly when its prefix and closing pass the transfer test. -/
namespace SixFoldRules
open SixFoldWords SixFoldState SixFoldSteps SixFoldSymmetry SixFoldArcs SixFoldColumns
open SixFoldCenter SixFoldBridge SixFoldConnections SixRowConnectivity SixRowIntervals FerlandBounds
open WeakGrid (Board transpose)

def columnRules (w : List ℕ) := ∀ j<w.length, RectLines.Minimum 3 6 (transpose (grid w) j)

theorem columns (w : List ℕ) (bound : ∀ m ∈ w,m<64) : columnRules w ↔ ∀ m ∈ w,allowed m := by
  have atJ (j : ℕ) (hj : j<w.length) : RectLines.Minimum 3 6 (transpose (grid w) j) ↔ allowed w[j] := by
    have eq := minimum_iff (transpose (grid w) j)
    change _ ↔ valid (column (grid w) j) at eq
    rw [eq,col_eq,show readMask w j=w[j] by simp [readMask,hj]]
    simpa [allowed] using (in_palette ⟨_,bound _ (List.getElem_mem hj)⟩).symm
  constructor
  · intro ok m h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.1 h
    exact (atJ j hj).mp (ok j hj)
  · exact fun ok j hj => (atJ j hj).mpr (ok _ (List.getElem_mem hj))

theorem rot_allowed (m : ℕ) (h : allowed m) : allowed (rotate m) := by
  have tab : ∀ z : Fin 64,allowed z → allowed (rotate z) := by unfold allowed; decide +kernel
  exact tab ⟨m,small h⟩ h

theorem folded_allowed (l : List ℕ) (o : Bool) (m : ℕ) (cs : m ∈ options o) :
    (∀ x ∈ folded o l m,allowed x) ↔ ∀ x ∈ l,allowed x := by
  constructor
  · intro h x hx
    exact h x (by simp [folded,hx])
  · intro left x hx
    simp only [folded,List.mem_append] at hx
    rcases hx with (h|mid)|r
    · exact left x h
    · cases o with
      | false => exact False.elim (List.not_mem_nil mid)
      | true =>
        obtain rfl : x=m := by simpa [middle] using mid
        simp [options] at cs
        rcases cs with rfl|rfl|rfl <;> unfold allowed <;> decide
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 r
      exact rot_allowed y (left y (List.mem_reverse.1 hy))

theorem all_small (l : List ℕ) (o : Bool) (m : ℕ) (left : ∀ a ∈ l,a<64) (cs : m ∈ options o) :
    ∀ a ∈ folded o l m,a<64 := by
  intro a h
  simp only [folded,List.mem_append] at h
  rcases h with (lh|mid)|r
  · exact left _ lh
  · cases o with
    | false => exact False.elim (List.not_mem_nil mid)
    | true =>
      obtain rfl : a=m := by simpa [middle] using mid
      simp [options] at cs
      omega
  · obtain ⟨y,_,rfl⟩ := List.mem_map.1 r
    exact rotate_small y

theorem equivalence (l : List ℕ) (o : Bool) (m : ℕ) (bounds : ∀ a ∈ l,a<64) (cs : m ∈ options o) :
    Rules 6 (folded o l m).length (grid (folded o l m)) ↔ scans 0 l ∧ centered (state l) o m=true := by
  let w := folded o l m
  have b := all_small l o m bounds cs
  have masks : columnRules w ↔ ∀ x ∈ l,allowed x := (columns w b).trans (folded_allowed l o m cs)
  have turn : Symmetric 6 w.length (grid w) := grid_turn (fixed o l m bounds cs)
  have linked (cols : columnRules w) : FerlandWalks.Connected (cell 6 w.length (grid w)) ↔
      joined 0 l ∧ bridge (lastMask l) (neighbor l o m) :=
    (SixFoldConnections.midpoint cols turn).trans (center_bridges l o m b cols)
  rw [prefix_iff l bounds,ending l bounds]
  constructor
  · intro ok
    obtain ⟨passed,seam⟩ := (row_rules l o m).mp ok.three.1
    obtain ⟨joins,endLink⟩ := (linked ok.three.2).mp ok.connected
    exact ⟨⟨masks.mp ok.three.2,joins,passed⟩,cs,endLink,seam⟩
  · rintro ⟨⟨all,joins,passed⟩,_,endLink,seam⟩
    have cols := masks.mpr all
    exact ⟨⟨(row_rules l o m).mpr ⟨passed,seam⟩,cols⟩,turn,(linked cols).mpr ⟨joins,endLink⟩⟩

theorem center_name {w : List ℕ} {o : Bool} {t : ℕ} (len : w.length=width o t)
    (turn : right w=w) (bound : ∀ m ∈ w,m<64) (cols : columnRules w) :
    SixFoldSymmetry.midpoint o w t ∈ options o := by
  cases o with
  | false => simp [SixFoldSymmetry.midpoint,options]
  | true =>
    change w.length=2*t+1 at len
    have inside : t<w.length := by omega
    have actual : readMask w t=w[t] := by simp [readMask,inside]
    have symm := at_fixed turn inside
    rw [show w.length-1-t=t by omega] at symm
    have given := (columns w bound).mp cols w[t] (List.getElem_mem inside)
    have tab : ∀ z : Fin 64,allowed z → z.val=rotate z → z.val ∈ options true := by unfold allowed; decide +kernel
    change readMask w t ∈ options true
    rw [actual] at symm ⊢
    exact tab ⟨_,bound _ (List.getElem_mem inside)⟩ given symm

end SixFoldRules
