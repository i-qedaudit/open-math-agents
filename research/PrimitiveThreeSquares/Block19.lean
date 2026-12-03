import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_8832_8895 : census 8832 8895=0 :=
  certify 8832 8895 94 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8896_8959 : census 8896 8959=0 :=
  certify 8896 8959 94 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_8960_9023 : census 8960 9023=0 :=
  certify 8960 9023 94 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_9024_9087 : census 9024 9087=0 :=
  certify 9024 9087 95 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
