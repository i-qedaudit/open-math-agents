import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15792_15823 : census 15792 15823=0 :=
  certify 15792 15823 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15824_15855 : census 15824 15855=0 :=
  certify 15824 15855 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15856_15887 : census 15856 15887=0 :=
  certify 15856 15887 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15888_15919 : census 15888 15919=0 :=
  certify 15888 15919 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
