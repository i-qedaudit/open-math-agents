import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_9344_9407 : census 9344 9407=0 :=
  certify 9344 9407 96 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9408_9471 : census 9408 9471=0 :=
  certify 9408 9471 97 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9472_9535 : census 9472 9535=0 :=
  certify 9472 9535 97 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9536_9599 : census 9536 9599=0 :=
  certify 9536 9599 97 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
