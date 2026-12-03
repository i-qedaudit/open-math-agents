import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15536_15567 : census 15536 15567=0 :=
  certify 15536 15567 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15568_15599 : census 15568 15599=0 :=
  certify 15568 15599 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15600_15631 : census 15600 15631=0 :=
  certify 15600 15631 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15632_15663 : census 15632 15663=0 :=
  certify 15632 15663 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
