import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_9856_9919 : census 9856 9919=0 :=
  certify 9856 9919 99 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9920_9983 : census 9920 9983=0 :=
  certify 9920 9983 99 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9984_9999 : census 9984 9999=0 :=
  certify 9984 9999 99 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10000_10031 : census 10000 10031=0 :=
  certify 10000 10031 100 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
