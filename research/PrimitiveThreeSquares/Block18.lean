import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_8576_8639 : census 8576 8639=0 :=
  certify 8576 8639 92 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8640_8703 : census 8640 8703=0 :=
  certify 8640 8703 93 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8704_8767 : census 8704 8767=0 :=
  certify 8704 8767 93 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8768_8831 : census 8768 8831=0 :=
  certify 8768 8831 93 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
