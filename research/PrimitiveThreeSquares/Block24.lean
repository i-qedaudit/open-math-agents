import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10032_10063 : census 10032 10063=0 :=
  certify 10032 10063 100 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10064_10095 : census 10064 10095=0 :=
  certify 10064 10095 100 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10096_10127 : census 10096 10127=0 :=
  certify 10096 10127 100 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10128_10159 : census 10128 10159=0 :=
  certify 10128 10159 100 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
