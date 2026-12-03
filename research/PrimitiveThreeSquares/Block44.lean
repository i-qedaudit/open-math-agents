import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12592_12623 : census 12592 12623=0 :=
  certify 12592 12623 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12624_12655 : census 12624 12655=0 :=
  certify 12624 12655 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12656_12687 : census 12656 12687=0 :=
  certify 12656 12687 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12688_12719 : census 12688 12719=0 :=
  certify 12688 12719 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
