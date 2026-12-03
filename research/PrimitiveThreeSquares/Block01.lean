import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_4332_4395 : census 4332 4395=0 :=
  certify 4332 4395 66 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4396_4459 : census 4396 4459=0 :=
  certify 4396 4459 66 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4460_4523 : census 4460 4523=0 :=
  certify 4460 4523 67 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4524_4587 : census 4524 4587=0 :=
  certify 4524 4587 67 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
