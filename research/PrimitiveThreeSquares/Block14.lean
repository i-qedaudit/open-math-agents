import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_7600_7663 : census 7600 7663=0 :=
  certify 7600 7663 87 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7664_7727 : census 7664 7727=0 :=
  certify 7664 7727 87 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7728_7791 : census 7728 7791=0 :=
  certify 7728 7791 88 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7792_7855 : census 7792 7855=0 :=
  certify 7792 7855 88 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
