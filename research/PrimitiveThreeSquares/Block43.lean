import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12464_12495 : census 12464 12495=0 :=
  certify 12464 12495 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12496_12527 : census 12496 12527=0 :=
  certify 12496 12527 111 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12528_12559 : census 12528 12559=0 :=
  certify 12528 12559 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12560_12591 : census 12560 12591=0 :=
  certify 12560 12591 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
