import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11184_11215 : census 11184 11215=0 :=
  certify 11184 11215 105 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11216_11247 : census 11216 11247=0 :=
  certify 11216 11247 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11248_11279 : census 11248 11279=0 :=
  certify 11248 11279 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11280_11311 : census 11280 11311=0 :=
  certify 11280 11311 106 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
