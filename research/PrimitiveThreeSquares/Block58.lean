import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14384_14415 : census 14384 14415=0 :=
  certify 14384 14415 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14416_14447 : census 14416 14447=0 :=
  certify 14416 14447 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14448_14479 : census 14448 14479=0 :=
  certify 14448 14479 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14480_14511 : census 14480 14511=0 :=
  certify 14480 14511 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
