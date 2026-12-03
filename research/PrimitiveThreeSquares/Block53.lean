import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_13744_13775 : census 13744 13775=0 :=
  certify 13744 13775 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13776_13807 : census 13776 13807=0 :=
  certify 13776 13807 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13808_13839 : census 13808 13839=0 :=
  certify 13808 13839 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_13840_13871 : census 13840 13871=0 :=
  certify 13840 13871 117 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
