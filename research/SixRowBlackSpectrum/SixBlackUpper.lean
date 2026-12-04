import BlackLower
import SixColumnShape
import SixCrossings
import SixReversal

/-! The two middle rows must together cross every vertical cut in a connected six-row optimum. -/
namespace SixBlackUpper
open WeakLines SixReversal BlackBands BlackLower FerlandBounds RectGrid Finset
open WeakGrid (Board transpose)

def rowBlack (n : ℕ) (w : Line) := ∑ j ∈ range n, black (w j)

theorem account (n : ℕ) (w : Line) : rowBlack n w+count n w+(adjacentLeft n w).card=n := by
  rw [adjacent_card]
  have atPos (i : ℕ) : black (w i)+(if w i=true ∧ (i=0 ∨ w (i-1)=false) then 1 else 0)+
      (if (w i=true ∧ 0 < i ∧ w (i-1)=true) then 1 else 0)=1 := by
    by_cases z : i=0 <;> cases a : w i <;> cases b : w (i-1) <;> simp_all [black]
  have combined : adjacentRight n w=(range n).filter (fun i => w i=true ∧ 0 < i ∧ w (i-1)=true) := by
    ext i
    simp [adjacentRight,whites,and_assoc]
  simp only [rowBlack,count,starts,combined,card_filter,←sum_add_distrib]
  rw [sum_congr rfl (fun i _ => atPos i)]
  simp

theorem at_least_three {n : ℕ} {w : Line} (ok : RectLines.Minimum 3 n w) :
    3*count n w ≤ (whites n w).card := by
  let domain := starts n w ×ˢ range 3
  let f (p : ℕ × ℕ) := p.1+p.2
  have inj : Set.InjOn f domain := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
    obtain ⟨as,ai⟩ := mem_product.mp ha
    obtain ⟨bs,bj⟩ := mem_product.mp hb
    have il := mem_range.mp ai
    have jl := mem_range.mp bj
    change a+i=b+j at eq
    rcases lt_trichotomy a b with lt|same|gt
    · have dist := RectLines.spaced ok as bs lt; omega
    · exact Prod.ext same (by omega)
    · have dist := RectLines.spaced ok bs as gt; omega
  have sub : domain.image f ⊆ whites n w := by
    intro v hv
    obtain ⟨⟨a,i⟩,inside,rfl⟩ := mem_image.mp hv
    obtain ⟨as,ai⟩ := mem_product.mp inside
    have il := mem_range.mp ai
    obtain ⟨bound,white⟩ := ok a as
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega),white _ (by dsimp [f]; omega) (by dsimp [f]; omega)⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  simpa only [domain,card_product,card_range,count,Nat.mul_comm] using le

theorem row_max {s : ℕ} {w : Line} (ok : RectLines.Minimum 3 (dim s) w)
    (sat : count (dim s) w=s+1) : rowBlack (dim s) w ≤ s+3 := by
  have low := at_least_three ok
  have both := color_partition (dim s) w
  have eq : rowBlack (dim s) w=(blacks (dim s) w).card := by
    unfold rowBlack blacks
    rw [card_filter]
    exact sum_congr rfl (fun i _ => by cases h : w i <;> simp [black])
  unfold dim at *
  omega

theorem pair_black {n i : ℕ} {g : Board} (ok : Rules 6 n g) (hi : i<6) :
    rowBlack n (g (5-i))=rowBlack n (g i) := by
  unfold rowBlack
  rw [←sum_range_reflect (fun j => black (g i j)) n]
  apply sum_congr rfl
  intro j hj
  have jb := mem_range.mp hj
  have turn := ok.turn i hi (n-1-j) (by omega)
  rw [show n-1-(n-1-j)=j by omega] at turn
  exact congrArg black turn

theorem bridge_bound {s : ℕ} {g : Board} (ok : Rules 6 (dim s) g)
    (occ : ∀ j<dim s, ∃ i<6, g i j=true) :
    dim s-1 ≤ (adjacentLeft (dim s) (g 2)).card+(adjacentLeft (dim s) (g 3)).card := by
  have sub : range (dim s-1) ⊆ adjacentLeft (dim s) (g 2) ∪ adjacentLeft (dim s) (g 3) := by
    intro j hj
    have hb := mem_range.mp hj
    have width : 0<dim s := by unfold dim; omega
    obtain ⟨a,ha,wa⟩ := occ 0 width
    obtain ⟨b,bs,wb⟩ := occ (dim s-1) (by omega)
    obtain ⟨i,hi,wi,wn⟩ := SixCrossings.board_crosses (k:=j) ok ⟨ha,width,wa⟩ ⟨bs,by omega,wb⟩ (by omega) hb
    have middle (c : ℕ) (hc : c<dim s) (wit : g i c=true) :
        g (if i<3 then 2 else 3) c=true := by
      obtain ⟨u,hu,live⟩ := occ c hc
      have min := ok.three.2 c hc
      by_cases top : i<3
      · simp only [if_pos top]
        by_contra! dark
        have miss := SixColumnShape.bottom_triple min ⟨u,hu,live⟩ (show g 2 c=false by simpa using dark) hi
        change g i c=decide (3 ≤ i) at miss
        simp [wit,show ¬3 ≤ i by omega] at miss
      · simp only [if_neg top]
        by_contra! dark
        have miss := SixColumnShape.top_triple min ⟨u,hu,live⟩ (show g 3 c=false by simpa using dark) hi
        change g i c=decide (i<3) at miss
        simp [wit,top] at miss
    have edge : j ∈ adjacentLeft (dim s) (g (if i<3 then 2 else 3)) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),middle _ (by omega) wi⟩,by omega,middle _ (by omega) wn⟩
    by_cases top : i<3
    · exact mem_union_left _ (by simpa only [if_pos top] using edge)
    · exact mem_union_right _ (by simpa only [if_neg top] using edge)
  exact (card_range _ ▸ card_le_card sub).trans (card_union_le _ _)

theorem black_upper {s : ℕ} {g : Board} (ok : Rules 6 (dim s) g)
    (opt : clues 6 (dim s) g=target 1 (s+1)) : cells 6 (dim s) g ≤ 6*s+16 := by
  have h := BlackLower.saturated (r:=0) (s:=s) ok.three opt
  have mirrored : clues (dim s) (dim 0) (transpose g)=target (s+1) (0+1) :=
    (Nat.add_comm ..).trans (opt.trans (Nat.add_comm ..))
  have v := BlackLower.saturated (r:=s) (s:=0) (g:=transpose g) (legal_transpose ok.three) mirrored
  have occ (j : ℕ) (hj : j<dim s) : ∃ i<6, g i j=true := by
    have one : count 6 (transpose g j)=1 := v j hj
    obtain ⟨i,hi⟩ : (starts 6 (transpose g j)).Nonempty := card_pos.mp (by change 0<count _ _; omega)
    obtain ⟨bound,live,_⟩ := mem_starts.mp hi
    exact ⟨i,bound,live⟩
  have across := bridge_bound ok occ
  have a := account (dim s) (g 2)
  have b := account (dim s) (g 3)
  have p0 := pair_black (i:=0) ok (by decide)
  have p1 := pair_black (i:=1) ok (by decide)
  have p2 := pair_black (i:=2) ok (by decide)
  change rowBlack _ (g 5)=_ at p0
  change rowBlack _ (g 4)=_ at p1
  change rowBlack _ (g 3)=_ at p2
  have c0 := row_max (ok.three.1 0 (by decide)) (h 0 (by decide))
  have c1 := row_max (ok.three.1 1 (by decide)) (h 1 (by decide))
  have c2 := h 2 (by decide)
  have c3 := h 3 (by decide)
  change ∑ i ∈ range 6, rowBlack _ (g i) ≤ _
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,p0,p1,p2]
  unfold dim at *
  omega

end SixBlackUpper
