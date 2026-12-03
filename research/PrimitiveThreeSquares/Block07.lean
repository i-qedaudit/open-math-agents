import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_5868_5931 : census 5868 5931=0 :=
  certify 5868 5931 77 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5932_5995 : census 5932 5995=0 :=
  certify 5932 5995 77 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5996_5999 : census 5996 5999=0 :=
  certify 5996 5999 77 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_6000_6063 : census 6000 6063=0 :=
  certify 6000 6063 77 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
