import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12208_12239 : census 12208 12239=0 :=
  certify 12208 12239 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12240_12271 : census 12240 12271=0 :=
  certify 12240 12271 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12272_12303 : census 12272 12303=0 :=
  certify 12272 12303 110 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12304_12335 : census 12304 12335=0 :=
  certify 12304 12335 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
