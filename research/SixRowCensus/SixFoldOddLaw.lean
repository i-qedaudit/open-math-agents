import SixFoldOddSeed
import SixFoldTrends

/-! The black-square distribution in the long odd family and all its exceptional widths. -/
namespace SixFoldOddLaw
open SixFoldStats SixFoldTrends SixFoldLayers SixFoldTable SixFoldOddLayers

def base : Histogram := [10,48,144,304,488,618,626,520,344,178,66,16]
def slope : Histogram := [2,12,40,90,152,200,210,176,116,58,20,4]

def term (k : ℕ) := start true (11+2*k)

theorem progression (k : ℕ) : Aligned (term k) (term (k+1)) (term (k+2)) := by
  have h := forever SixFoldOddSeed.seed (1+2*k) 0
  simpa only [term,start,level,show 10+(1+2*k)=11+2*k by omega,
    show 11+2*(k+1)=11+2*k+2 by omega,show 11+2*(k+2)=11+2*k+4 by omega] using h

set_option maxRecDepth 100000 in
theorem initial_grid : term 0=some (53,pad 12 base) := by
  change entry (level true 11) 0=_
  rw [level11]
  decide +kernel

set_option maxRecDepth 100000 in
theorem second_grid : term 1=some (63,pad 15 (add base slope)) := by
  change entry (level true 13) 0=_
  rw [level13]
  decide +kernel

theorem histogram (k : ℕ) : weight (term k)=slide (12+3*k) (fun i => coefficient base i+k*coefficient slope i) := by
  apply explicit _ _ _ _ progression
  · funext j
    rw [initial_grid]
    exact coefficient_pad ..
  · funext j
    rw [second_grid]
    simp only [weight,coefficient_pad,coefficient_add,slide]

theorem score (k : ℕ) : height (term k)=53+10*k+1 :=
  explicit_score _ _ progression (by rw [initial_grid]; rfl) k

theorem totals : base.sum=3362 ∧ slope.sum=1080 := by decide

set_option maxRecDepth 100000 in
theorem width3 : start true 1=some (9,pad 0 [1]) := by
  unfold start
  rw [level1]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width7 : start true 3=some (15,pad 1 [1]) := by
  unfold start
  rw [level3]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width11 : start true 5=some (23,pad 3 [6,12,28,52,70,76,72,60,42,26,12,4]) := by
  unfold start
  rw [level5]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width15 : start true 7=some (33,pad 6 [6,24,64,128,194,236,230,188,126,66,26,8]) := by
  unfold start
  rw [level7]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width19 : start true 9=some (43,pad 9 [8,36,104,214,336,418,418,346,230,122,46,12]) := by
  unfold start
  rw [level9]
  decide +kernel

end SixFoldOddLaw
