import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10288_10319 : census 10288 10319=0 :=
  certify 10288 10319 101 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10320_10351 : census 10320 10351=0 :=
  certify 10320 10351 101 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10352_10383 : census 10352 10383=0 :=
  certify 10352 10383 101 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10384_10415 : census 10384 10415=0 :=
  certify 10384 10415 102 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
