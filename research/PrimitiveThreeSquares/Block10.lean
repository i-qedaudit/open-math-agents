import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_6576_6639 : census 6576 6639=0 :=
  certify 6576 6639 81 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6640_6703 : census 6640 6703=0 :=
  certify 6640 6703 81 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6704_6767 : census 6704 6767=0 :=
  certify 6704 6767 82 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6768_6831 : census 6768 6831=0 :=
  certify 6768 6831 82 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
