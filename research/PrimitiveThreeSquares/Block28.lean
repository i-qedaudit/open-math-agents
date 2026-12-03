import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10544_10575 : census 10544 10575=0 :=
  certify 10544 10575 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10576_10607 : census 10576 10607=0 :=
  certify 10576 10607 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10608_10639 : census 10608 10639=0 :=
  certify 10608 10639 103 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10640_10671 : census 10640 10671=0 :=
  certify 10640 10671 103 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
