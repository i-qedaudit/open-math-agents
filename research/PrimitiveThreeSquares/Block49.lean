import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13232_13263 : census 13232 13263=0 :=
  certify 13232 13263 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13264_13295 : census 13264 13295=0 :=
  certify 13264 13295 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13296_13327 : census 13296 13327=0 :=
  certify 13296 13327 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13328_13359 : census 13328 13359=0 :=
  certify 13328 13359 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
