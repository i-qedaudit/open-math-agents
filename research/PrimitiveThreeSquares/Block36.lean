import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11568_11599 : census 11568 11599=0 :=
  certify 11568 11599 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11600_11631 : census 11600 11631=0 :=
  certify 11600 11631 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11632_11663 : census 11632 11663=0 :=
  certify 11632 11663 107 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11664_11695 : census 11664 11695=0 :=
  certify 11664 11695 108 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
