import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11824_11855 : census 11824 11855=0 :=
  certify 11824 11855 108 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11856_11887 : census 11856 11887=0 :=
  certify 11856 11887 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11888_11919 : census 11888 11919=0 :=
  certify 11888 11919 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11920_11951 : census 11920 11951=0 :=
  certify 11920 11951 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
