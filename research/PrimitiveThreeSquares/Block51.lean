import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13488_13519 : census 13488 13519=0 :=
  certify 13488 13519 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13520_13551 : census 13520 13551=0 :=
  certify 13520 13551 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13552_13583 : census 13552 13583=0 :=
  certify 13552 13583 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13584_13615 : census 13584 13615=0 :=
  certify 13584 13615 116 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
