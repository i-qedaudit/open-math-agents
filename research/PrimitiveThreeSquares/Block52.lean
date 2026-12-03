import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13616_13647 : census 13616 13647=0 :=
  certify 13616 13647 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13648_13679 : census 13648 13679=0 :=
  certify 13648 13679 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13680_13711 : census 13680 13711=0 :=
  certify 13680 13711 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13712_13743 : census 13712 13743=0 :=
  certify 13712 13743 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
