import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11056_11087 : census 11056 11087=0 :=
  certify 11056 11087 105 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11088_11119 : census 11088 11119=0 :=
  certify 11088 11119 105 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11120_11151 : census 11120 11151=0 :=
  certify 11120 11151 105 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11152_11183 : census 11152 11183=0 :=
  certify 11152 11183 105 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
