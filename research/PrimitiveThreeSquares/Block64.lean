import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15152_15183 : census 15152 15183=0 :=
  certify 15152 15183 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15184_15215 : census 15184 15215=0 :=
  certify 15184 15215 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15216_15247 : census 15216 15247=0 :=
  certify 15216 15247 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15248_15279 : census 15248 15279=0 :=
  certify 15248 15279 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
