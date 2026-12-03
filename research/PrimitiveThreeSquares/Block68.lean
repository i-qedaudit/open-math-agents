import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15664_15695 : census 15664 15695=0 :=
  certify 15664 15695 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15696_15727 : census 15696 15727=0 :=
  certify 15696 15727 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15728_15759 : census 15728 15759=0 :=
  certify 15728 15759 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15760_15791 : census 15760 15791=0 :=
  certify 15760 15791 125 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
