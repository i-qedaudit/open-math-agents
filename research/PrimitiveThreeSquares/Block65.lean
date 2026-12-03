import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15280_15311 : census 15280 15311=0 :=
  certify 15280 15311 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15312_15343 : census 15312 15343=0 :=
  certify 15312 15343 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15344_15375 : census 15344 15375=0 :=
  certify 15344 15375 123 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15376_15407 : census 15376 15407=0 :=
  certify 15376 15407 124 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
