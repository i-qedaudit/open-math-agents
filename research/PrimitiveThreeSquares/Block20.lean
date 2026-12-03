import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_9088_9151 : census 9088 9151=0 :=
  certify 9088 9151 95 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9152_9215 : census 9152 9215=0 :=
  certify 9152 9215 95 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9216_9279 : census 9216 9279=0 :=
  certify 9216 9279 96 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9280_9343 : census 9280 9343=0 :=
  certify 9280 9343 96 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
