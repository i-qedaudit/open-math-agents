import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10672_10703 : census 10672 10703=0 :=
  certify 10672 10703 103 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10704_10735 : census 10704 10735=0 :=
  certify 10704 10735 103 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10736_10767 : census 10736 10767=0 :=
  certify 10736 10767 103 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10768_10799 : census 10768 10799=0 :=
  certify 10768 10799 103 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
