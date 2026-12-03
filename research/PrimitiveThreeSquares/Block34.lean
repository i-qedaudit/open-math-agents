import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11312_11343 : census 11312 11343=0 :=
  certify 11312 11343 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11344_11375 : census 11344 11375=0 :=
  certify 11344 11375 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11376_11407 : census 11376 11407=0 :=
  certify 11376 11407 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11408_11439 : census 11408 11439=0 :=
  certify 11408 11439 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
