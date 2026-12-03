import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14000_14031 : census 14000 14031=0 :=
  certify 14000 14031 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14032_14063 : census 14032 14063=0 :=
  certify 14032 14063 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14064_14095 : census 14064 14095=0 :=
  certify 14064 14095 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14096_14127 : census 14096 14127=0 :=
  certify 14096 14127 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
