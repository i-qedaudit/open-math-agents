import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15024_15055 : census 15024 15055=0 :=
  certify 15024 15055 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15056_15087 : census 15056 15087=0 :=
  certify 15056 15087 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15088_15119 : census 15088 15119=0 :=
  certify 15088 15119 122 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15120_15151 : census 15120 15151=0 :=
  certify 15120 15151 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
