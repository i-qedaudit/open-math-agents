import SixFoldAcross
import SixFoldWeights
import CrosswordRigidity

/-! Each accepted labeled path gives an admissible picture with its exact clue and black-square counts. -/
namespace SixFoldRealization
open SixFoldWords SixFoldState SixFoldSteps SixFoldSymmetry SixFoldRules SixFoldTotals SixFoldWeights SixFoldAcross
open SixFoldColumns SixFoldCensus SixFoldArcs SixFoldPaths SixFoldTable
open CrosswordRigidity FerlandBounds RectGrid
open WeakGrid (Board transpose)

def display (o : Bool) (t : ℕ) (p : Trace) : Picture 6 (width o t) := picture 6 (width o t) (grid (folded o p.left p.center))

theorem start_code : code 0=0 := by simp [code,dimensions.2.2.2.2]

theorem accepted (o : Bool) (t : ℕ) (p : Trace) : p ∈ draws o t 0 ↔ represents 0 t o p := by
  rw [recognize o t (by decide : 0<234),start_code]

theorem small_left {s : ℕ} {l : List ℕ} (ok : scans s l) : ∀ m ∈ l,m<64 := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    intro m hm
    rcases List.mem_cons.1 hm with rfl|h
    · exact small (legal_mask ok.1)
    · exact ih ok.2 m h

theorem board_score (l : List ℕ) (o : Bool) (m : ℕ) (ok : scans 0 l) (endOk : centered (state l) o m=true) :
    clues 6 (folded o l m).length (grid (folded o l m))=score 0 o m l := by
  have bound := small_left ok
  have cs := centered_option endOk
  have rules := (equivalence l o m bound cs).mpr ⟨ok,endOk⟩
  rw [clues,folded_down l o m bound cs rules.three.2,full_score,prefix_score l ok]
  change _=2*down l+delta l+closeClues (state l) o m
  cases o with
  | false => rw [even_across]; simp; omega
  | true =>
    rw [odd_across l m cs]
    by_cases zero : m=0
    · subst m
      have st : state l=0 := by simpa [centered] using endOk
      simp [closeClues,st,used,SixFoldColumns.changes,rows,white,age]
      omega
    · simp [closeClues,used,zero]
      omega

theorem sound {o : Bool} {t : ℕ} {p : Trace} (mem : p ∈ draws o t 0) :
    Rules 6 (width o t) (grid (folded o p.left p.center)) ∧
    clues 6 (width o t) (grid (folded o p.left p.center))=p.clues ∧
    blackSquares (display o t p)=2*p.pairs := by
  obtain ⟨len,pass,mid,scoreEq,inkEq⟩ := (accepted o t p).mp mem
  change centered (state p.left) o p.center=true at mid
  have wide := folded_width p.left p.center o
  rw [len] at wide
  have cs := centered_option mid
  have bounds := small_left pass
  refine ⟨wide ▸ (equivalence p.left o p.center bounds cs).mpr ⟨pass,mid⟩,?_,?_⟩
  · rw [←wide,board_score _ _ _ pass mid,scoreEq]
  · rw [display,picture_count,←wide,black_pairs _ _ _ bounds cs,inkEq]

theorem bounded_congr {h n : ℕ} {f g : Board} (agree : ∀ i<h, ∀ j<n,f i j=g i j) (ok : Rules h n f) :
    Rules h n g ∧ clues h n f=clues h n g := by
  have line {d : ℕ} {a b : WeakLines.Line} (eq : ∀ j<d,a j=b j) (ha : RectLines.Minimum 3 d a) : RectLines.Minimum 3 d b := by
    rw [SixRowTriples.cover_iff] at ha ⊢
    intro j hj wb
    obtain ⟨s,le,up,fit,interval⟩ := ha j hj ((eq j hj).trans wb)
    exact ⟨s,le,up,fit,fun k low high => (eq k (by omega)).symm.trans (interval k low high)⟩
  have cells : cell h n f=cell h n g := by
    funext ⟨i,j⟩
    apply propext
    exact ⟨fun ⟨hi,hj,w⟩ => ⟨hi,hj,(agree i hi j hj).symm.trans w⟩,
      fun ⟨hi,hj,w⟩ => ⟨hi,hj,(agree i hi j hj).trans w⟩⟩
  refine ⟨⟨⟨fun i hi => line (agree i hi) (ok.three.1 i hi),
    fun j hj => line (fun i hi => agree i hi j hj) (ok.three.2 j hj)⟩,?_,cells ▸ ok.connected⟩,?_⟩
  · intro i hi j hj
    rw [←agree i hi j hj,←agree (h-1-i) (by omega) (n-1-j) (by omega),ok.turn i hi j hj]
  · unfold clues rowScore
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => SixReversal.count_congr (agree i (Finset.mem_range.mp hi)))
    · exact Finset.sum_congr rfl (fun j hj => SixReversal.count_congr (w:=transpose f j) (v:=transpose g j)
        (fun i hi => agree i hi j (Finset.mem_range.mp hj)))

end SixFoldRealization
