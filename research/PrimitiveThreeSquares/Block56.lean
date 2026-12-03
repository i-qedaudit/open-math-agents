import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14128_14159 : census 14128 14159=0 :=
  certify 14128 14159 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14160_14191 : census 14160 14191=0 :=
  certify 14160 14191 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14192_14223 : census 14192 14223=0 :=
  certify 14192 14223 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14224_14255 : census 14224 14255=0 :=
  certify 14224 14255 119 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
