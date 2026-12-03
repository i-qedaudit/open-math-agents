import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_7088_7151 : census 7088 7151=0 :=
  certify 7088 7151 84 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7152_7215 : census 7152 7215=0 :=
  certify 7152 7215 84 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7216_7279 : census 7216 7279=0 :=
  certify 7216 7279 85 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7280_7343 : census 7280 7343=0 :=
  certify 7280 7343 85 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
