import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_16176_16207 : census 16176 16207=0 :=
  certify 16176 16207 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16208_16239 : census 16208 16239=0 :=
  certify 16208 16239 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16240_16271 : census 16240 16271=0 :=
  certify 16240 16271 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16272_16303 : census 16272 16303=0 :=
  certify 16272 16303 127 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
