import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11696_11727 : census 11696 11727=0 :=
  certify 11696 11727 108 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11728_11759 : census 11728 11759=0 :=
  certify 11728 11759 108 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11760_11791 : census 11760 11791=0 :=
  certify 11760 11791 108 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11792_11823 : census 11792 11823=0 :=
  certify 11792 11823 108 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
