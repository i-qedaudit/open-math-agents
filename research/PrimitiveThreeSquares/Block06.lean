import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_5612_5675 : census 5612 5675=0 :=
  certify 5612 5675 75 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5676_5739 : census 5676 5739=0 :=
  certify 5676 5739 75 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5740_5803 : census 5740 5803=0 :=
  certify 5740 5803 76 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5804_5867 : census 5804 5867=0 :=
  certify 5804 5867 76 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
