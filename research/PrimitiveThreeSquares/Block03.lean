import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_4844_4907 : census 4844 4907=0 :=
  certify 4844 4907 70 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4908_4971 : census 4908 4971=0 :=
  certify 4908 4971 70 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_4972_5035 : census 4972 5035=0 :=
  certify 4972 5035 70 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_5036_5099 : census 5036 5099=0 :=
  certify 5036 5099 71 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
