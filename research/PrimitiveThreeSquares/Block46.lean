import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12848_12879 : census 12848 12879=0 :=
  certify 12848 12879 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12880_12911 : census 12880 12911=0 :=
  certify 12880 12911 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12912_12943 : census 12912 12943=0 :=
  certify 12912 12943 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12944_12975 : census 12944 12975=0 :=
  certify 12944 12975 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
