import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11440_11471 : census 11440 11471=0 :=
  certify 11440 11471 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11472_11503 : census 11472 11503=0 :=
  certify 11472 11503 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11504_11535 : census 11504 11535=0 :=
  certify 11504 11535 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11536_11567 : census 11536 11567=0 :=
  certify 11536 11567 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
