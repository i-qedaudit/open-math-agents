import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_4076_4139 : census 4076 4139=0 :=
  certify 4076 4139 64 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4140_4203 : census 4140 4203=0 :=
  certify 4140 4203 64 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4204_4267 : census 4204 4267=0 :=
  certify 4204 4267 65 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4268_4331 : census 4268 4331=0 :=
  certify 4268 4331 65 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
