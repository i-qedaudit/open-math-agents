import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12336_12367 : census 12336 12367=0 :=
  certify 12336 12367 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12368_12399 : census 12368 12399=0 :=
  certify 12368 12399 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12400_12431 : census 12400 12431=0 :=
  certify 12400 12431 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12432_12463 : census 12432 12463=0 :=
  certify 12432 12463 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
