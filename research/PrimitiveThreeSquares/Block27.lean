import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10416_10447 : census 10416 10447=0 :=
  certify 10416 10447 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10448_10479 : census 10448 10479=0 :=
  certify 10448 10479 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10480_10511 : census 10480 10511=0 :=
  certify 10480 10511 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10512_10543 : census 10512 10543=0 :=
  certify 10512 10543 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
