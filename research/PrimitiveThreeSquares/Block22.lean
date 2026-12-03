import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_9600_9663 : census 9600 9663=0 :=
  certify 9600 9663 98 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9664_9727 : census 9664 9727=0 :=
  certify 9664 9727 98 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9728_9791 : census 9728 9791=0 :=
  certify 9728 9791 98 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9792_9855 : census 9792 9855=0 :=
  certify 9792 9855 99 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
