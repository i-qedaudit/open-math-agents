import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15408_15439 : census 15408 15439=0 :=
  certify 15408 15439 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15440_15471 : census 15440 15471=0 :=
  certify 15440 15471 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15472_15503 : census 15472 15503=0 :=
  certify 15472 15503 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15504_15535 : census 15504 15535=0 :=
  certify 15504 15535 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
