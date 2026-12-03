import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14256_14287 : census 14256 14287=0 :=
  certify 14256 14287 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14288_14319 : census 14288 14319=0 :=
  certify 14288 14319 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14320_14351 : census 14320 14351=0 :=
  certify 14320 14351 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14352_14383 : census 14352 14383=0 :=
  certify 14352 14383 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
