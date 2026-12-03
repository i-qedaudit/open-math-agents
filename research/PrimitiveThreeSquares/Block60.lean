import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14640_14671 : census 14640 14671=0 :=
  certify 14640 14671 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14672_14703 : census 14672 14703=0 :=
  certify 14672 14703 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14704_14735 : census 14704 14735=0 :=
  certify 14704 14735 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14736_14767 : census 14736 14767=0 :=
  certify 14736 14767 121 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
