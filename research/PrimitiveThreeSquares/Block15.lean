import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_7856_7919 : census 7856 7919=0 :=
  certify 7856 7919 88 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7920_7983 : census 7920 7983=0 :=
  certify 7920 7983 89 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_7984_8047 : census 7984 8047=0 :=
  certify 7984 8047 89 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8048_8111 : census 8048 8111=0 :=
  certify 8048 8111 90 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
