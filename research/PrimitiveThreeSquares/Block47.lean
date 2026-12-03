import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12976_13007 : census 12976 13007=0 :=
  certify 12976 13007 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13008_13039 : census 13008 13039=0 :=
  certify 13008 13039 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13040_13071 : census 13040 13071=0 :=
  certify 13040 13071 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13072_13103 : census 13072 13103=0 :=
  certify 13072 13103 114 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
