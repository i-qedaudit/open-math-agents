import SixFoldEvenSeed
import SixFoldTrends

/-! The black-square distribution in the long even family and all its exceptional widths. -/
namespace SixFoldEvenLaw
open SixFoldStats SixFoldTrends SixFoldLayers SixFoldTable SixFoldEvenLayers

def base : Histogram := [14,92,356,956,1958,3170,4156,4472,3964,2882,1676,752,238,44]
def slope : Histogram := [2,16,68,194,412,684,914,996,888,642,368,160,48,8]

def term (k : ℕ) := start false (16+2*k)

theorem progression (k : ℕ) : Aligned (term k) (term (k+1)) (term (k+2)) := by
  have h := forever SixFoldEvenSeed.seed (1+2*k) 0
  simpa only [term,start,level,show 15+(1+2*k)=16+2*k by omega,
    show 16+2*(k+1)=16+2*k+2 by omega,show 16+2*(k+2)=16+2*k+4 by omega] using h

set_option maxRecDepth 100000 in
theorem initial_grid : term 0=some (74,pad 18 base) := by
  change entry (level false 16) 0=_
  rw [level16]
  decide +kernel

set_option maxRecDepth 100000 in
theorem second_grid : term 1=some (84,pad 21 (add base slope)) := by
  change entry (level false 18) 0=_
  rw [level18]
  decide +kernel

theorem histogram (k : ℕ) : weight (term k)=slide (18+3*k) (fun i => coefficient base i+k*coefficient slope i) := by
  apply explicit _ _ _ _ progression
  · funext j
    rw [initial_grid]
    exact coefficient_pad ..
  · funext j
    rw [second_grid]
    simp only [weight,coefficient_pad,coefficient_add,slide]

theorem score (k : ℕ) : height (term k)=74+10*k+1 :=
  explicit_score _ _ progression (by rw [initial_grid]; rfl) k

theorem totals : base.sum=24730 ∧ slope.sum=5400 := by decide

set_option maxRecDepth 100000 in
theorem width4 : start false 2=some (10,pad 0 [1,2,2,2]) := by
  unfold start
  rw [level2]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width8 : start false 4=some (18,pad 2 [2,4,2,2]) := by
  unfold start
  rw [level4]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width12 : start false 6=some (28,pad 5 [4,6,4,4]) := by
  unfold start
  rw [level6]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width16 : start false 8=some (36,pad 7 [4,6,4,4]) := by
  unfold start
  rw [level8]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width20 : start false 10=some (46,pad 10 [8,12,8,8]) := by
  unfold start
  rw [level10]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width24 : start false 12=some (54,pad 12 [18,72,228,576,1134,1802,2328,2480,2190,1600,942,434,142,28]) := by
  unfold start
  rw [level12]
  decide +kernel

set_option maxRecDepth 100000 in
theorem width28 : start false 14=some (64,pad 15 [28,100,304,778,1546,2486,3242,3476,3076,2240,1308,592,190,36]) := by
  unfold start
  rw [level14]
  decide +kernel

end SixFoldEvenLaw
