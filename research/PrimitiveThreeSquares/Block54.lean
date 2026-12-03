import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13872_13903 : census 13872 13903=0 :=
  certify 13872 13903 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13904_13935 : census 13904 13935=0 :=
  certify 13904 13935 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13936_13967 : census 13936 13967=0 :=
  certify 13936 13967 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13968_13999 : census 13968 13999=0 :=
  certify 13968 13999 118 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
