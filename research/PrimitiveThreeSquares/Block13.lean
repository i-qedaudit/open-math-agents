import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_7344_7407 : census 7344 7407=0 :=
  certify 7344 7407 86 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7408_7471 : census 7408 7471=0 :=
  certify 7408 7471 86 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7472_7535 : census 7472 7535=0 :=
  certify 7472 7535 86 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7536_7599 : census 7536 7599=0 :=
  certify 7536 7599 87 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
