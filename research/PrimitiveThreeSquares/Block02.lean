import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_4588_4651 : census 4588 4651=0 :=
  certify 4588 4651 68 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4652_4715 : census 4652 4715=0 :=
  certify 4652 4715 68 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4716_4779 : census 4716 4779=0 :=
  certify 4716 4779 69 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4780_4843 : census 4780 4843=0 :=
  certify 4780 4843 69 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
