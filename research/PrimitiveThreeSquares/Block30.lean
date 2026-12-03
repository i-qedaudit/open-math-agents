import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10800_10831 : census 10800 10831=0 :=
  certify 10800 10831 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10832_10863 : census 10832 10863=0 :=
  certify 10832 10863 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10864_10895 : census 10864 10895=0 :=
  certify 10864 10895 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10896_10927 : census 10896 10927=0 :=
  certify 10896 10927 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
