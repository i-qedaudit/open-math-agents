import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_15920_15951 : census 15920 15951=0 :=
  certify 15920 15951 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15952_15983 : census 15952 15983=0 :=
  certify 15952 15983 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_15984_16015 : census 15984 16015=0 :=
  certify 15984 16015 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_16016_16047 : census 16016 16047=0 :=
  certify 16016 16047 126 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
