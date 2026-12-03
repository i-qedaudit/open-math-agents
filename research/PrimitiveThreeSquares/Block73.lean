import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_16304_16335 : census 16304 16335=0 :=
  certify 16304 16335 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16336_16367 : census 16336 16367=0 :=
  certify 16336 16367 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16368_16384 : census 16368 16384=0 :=
  certify 16368 16384 128 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
