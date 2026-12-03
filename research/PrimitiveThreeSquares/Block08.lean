import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_6064_6127 : census 6064 6127=0 :=
  certify 6064 6127 78 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6128_6191 : census 6128 6191=0 :=
  certify 6128 6191 78 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6192_6255 : census 6192 6255=0 :=
  certify 6192 6255 79 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6256_6319 : census 6256 6319=0 :=
  certify 6256 6319 79 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
