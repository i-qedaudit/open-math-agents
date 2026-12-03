import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_6320_6383 : census 6320 6383=0 :=
  certify 6320 6383 79 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6384_6447 : census 6384 6447=0 :=
  certify 6384 6447 80 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6448_6511 : census 6448 6511=0 :=
  certify 6448 6511 80 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6512_6575 : census 6512 6575=0 :=
  certify 6512 6575 81 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
