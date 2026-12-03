import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_11952_11983 : census 11952 11983=0 :=
  certify 11952 11983 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11984_12015 : census 11984 12015=0 :=
  certify 11984 12015 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12016_12047 : census 12016 12047=0 :=
  certify 12016 12047 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12048_12079 : census 12048 12079=0 :=
  certify 12048 12079 109 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
