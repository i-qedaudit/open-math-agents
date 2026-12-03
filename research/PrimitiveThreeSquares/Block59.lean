import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_14512_14543 : census 14512 14543=0 :=
  certify 14512 14543 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14544_14575 : census 14544 14575=0 :=
  certify 14544 14575 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14576_14607 : census 14576 14607=0 :=
  certify 14576 14607 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_14608_14639 : census 14608 14639=0 :=
  certify 14608 14639 120 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
