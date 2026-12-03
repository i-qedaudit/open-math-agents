import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13360_13391 : census 13360 13391=0 :=
  certify 13360 13391 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13392_13423 : census 13392 13423=0 :=
  certify 13392 13423 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13424_13455 : census 13424 13455=0 :=
  certify 13424 13455 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13456_13487 : census 13456 13487=0 :=
  certify 13456 13487 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
