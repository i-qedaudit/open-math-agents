import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13104_13135 : census 13104 13135=0 :=
  certify 13104 13135 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13136_13167 : census 13136 13167=0 :=
  certify 13136 13167 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13168_13199 : census 13168 13199=0 :=
  certify 13168 13199 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13200_13231 : census 13200 13231=0 :=
  certify 13200 13231 115 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
