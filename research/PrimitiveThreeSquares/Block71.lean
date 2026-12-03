import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_16048_16079 : census 16048 16079=0 :=
  certify 16048 16079 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16080_16111 : census 16080 16111=0 :=
  certify 16080 16111 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16112_16143 : census 16112 16143=0 :=
  certify 16112 16143 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16144_16175 : census 16144 16175=0 :=
  certify 16144 16175 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
