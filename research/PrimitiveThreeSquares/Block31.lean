import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_10928_10959 : census 10928 10959=0 :=
  certify 10928 10959 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10960_10991 : census 10960 10991=0 :=
  certify 10960 10991 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_10992_11023 : census 10992 11023=0 :=
  certify 10992 11023 104 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_11024_11055 : census 11024 11055=0 :=
  certify 11024 11055 105 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
