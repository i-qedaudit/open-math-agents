import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_5356_5419 : census 5356 5419=0 :=
  certify 5356 5419 73 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5420_5483 : census 5420 5483=0 :=
  certify 5420 5483 74 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5484_5547 : census 5484 5547=0 :=
  certify 5484 5547 74 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5548_5611 : census 5548 5611=0 :=
  certify 5548 5611 74 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
