import SixRowConnectivity
import SixRowCrosswords

/-! Direct three-row description of a six-row grid. Each white square must belong to a white triple. -/
namespace SixRowTriples
open SixRowIntervals SixRowConnectivity FerlandBounds WeakLines
open WeakGrid (Board transpose)

def covered (n : ℕ) (w : Line) := ∀ i<n, w i=true → ∃ s, s ≤ i ∧ i<s+3 ∧ s+3 ≤ n ∧
  ∀ j, s ≤ j → j<s+3 → w j=true

theorem cover_iff (n : ℕ) (w : Line) : RectLines.Minimum 3 n w ↔ covered n w := by
  constructor
  · intro ok i hi white
    obtain ⟨s,hs,lo,through⟩ := SixColumnShape.covering hi white
    by_cases early : i<s+3
    · exact ⟨s,lo,early,(ok s hs).1,(ok s hs).2⟩
    · refine ⟨i-2,by omega,by omega,by omega,?_⟩
      intro j a b
      exact through j (by omega) (by omega)
  · intro cover i hs
    obtain ⟨hi,white,first⟩ := mem_starts.mp hs
    obtain ⟨s,lo,up,fit,allWhite⟩ := cover i hi white
    have eq : s=i := by
      rcases first with rfl|black
      · omega
      · by_contra ne
        have wprev := allWhite (i-1) (by omega) (by omega)
        simp [black] at wprev
    subst s
    exact ⟨fit,allWhite⟩

theorem min_reverse {n : ℕ} {w : Line} (h : RectLines.Minimum 3 n w) :
    RectLines.Minimum 3 n (SixReversal.rev n w) := by
  apply (cover_iff ..).mpr
  intro i hi white
  obtain ⟨s,lo,up,fit,allWhite⟩ := (cover_iff ..).mp h (n-1-i) (by omega) white
  refine ⟨n-s-3,by omega,by omega,by omega,?_⟩
  intro j low high
  exact allWhite (n-1-j) (by omega) (by omega)

def draw (n : ℕ) (a b c : Line) : Board := fun i j =>
  match i with
  | 0 => a j | 1 => b j | 2 => c j | 3 => c (n-1-j) | 4 => b (n-1-j) | _ => a (n-1-j)

def horizontal (n : ℕ) (a b c : Line) :=
  RectLines.Minimum 3 n a ∧ RectLines.Minimum 3 n b ∧ RectLines.Minimum 3 n c

def nested (n : ℕ) (a b c : Line) :=
  ∀ j<n, chain (a j) (b j) (c j) ∧
    (c j=true → c (n-1-j)=false → a j=true) ∧
    (c j=true → c (n-1-j)=true → b j=true ∨ b (n-1-j)=true)

theorem rotated (n : ℕ) (a b c : Line) : Symmetric 6 n (draw n a b c) := by
  intro i hi j hj
  interval_cases i <;> simp [draw,show n-1-(n-1-j)=j by omega]

theorem columns_iff (n : ℕ) (a b c : Line) : (∀ j<n, RectLines.Minimum 3 6 (transpose (draw n a b c) j)) ↔ nested n a b c := by
  have atCol (j : ℕ) : RectLines.Minimum 3 6 (transpose (draw n a b c) j) ↔ shape (column (draw n a b c) j) :=
    (minimum_iff _).trans (column_shape _)
  constructor
  · intro h j hj
    obtain ⟨topChain,_,forced,_,both⟩ := (atCol j).mp (h j hj)
    exact ⟨topChain,fun l r => forced ⟨l,r⟩,both⟩
  · intro h j hj
    obtain ⟨front,topOnly,both⟩ := h j hj
    have rev := h (n-1-j) (by omega)
    rw [show n-1-(n-1-j)=j by omega] at rev
    apply (atCol j).mpr
    exact ⟨front,rev.1,fun ⟨l,r⟩ => topOnly l r,fun ⟨l,r⟩ => rev.2.1 r l,both⟩

theorem rules_iff (n : ℕ) (a b c : Line) : Rules 6 n (draw n a b c) ↔
    horizontal n a b c ∧ nested n a b c ∧ contiguous n (draw n a b c) ∧ adjacentColumns n (draw n a b c) := by
  constructor
  · intro ok
    exact ⟨⟨ok.three.1 0 (by decide),ok.three.1 1 (by decide),ok.three.1 2 (by decide)⟩,
      (columns_iff ..).mp ok.three.2,(connection ok.three.2).mp ok.connected⟩
  · rintro ⟨⟨ha,hb,hc⟩,nest,interval,bridges⟩
    have cols := (columns_iff ..).mpr nest
    refine ⟨⟨?_,cols⟩,rotated n a b c,(connection cols).mpr ⟨interval,bridges⟩⟩
    intro i hi
    interval_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact min_reverse hc
    · exact min_reverse hb
    · exact min_reverse ha

theorem reconstruction {n : ℕ} {g : Board} (turn : Symmetric 6 n g) {i j : ℕ} (hi : i<6) (hj : j<n) :
    draw n (g 0) (g 1) (g 2) i j=g i j := by
  interval_cases i
  · rfl
  · rfl
  · rfl
  · exact (turn 3 (by decide) j hj)
  · exact (turn 4 (by decide) j hj)
  · exact (turn 5 (by decide) j hj)

def occupiedCount (n : ℕ) (c : Line) := ((Finset.range n).filter
  (fun j => c j=true ∨ c (n-1-j)=true)).card

theorem clue_count {n : ℕ} {a b c : Line} (ok : Rules 6 n (draw n a b c)) :
    RectGrid.clues 6 n (draw n a b c)=2*(count n a+count n b+count n c)+occupiedCount n c := by
  unfold RectGrid.clues
  rw [SixTotals.rows ok]
  congr 1
  unfold RectGrid.rowScore occupiedCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  exact count_iff (transpose (draw n a b c) j) (ok.three.2 _ (Finset.mem_range.mp hj))

end SixRowTriples
