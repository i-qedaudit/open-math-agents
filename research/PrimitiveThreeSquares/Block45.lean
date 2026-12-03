import research.PrimitiveThreeSquares.Census

/-! Kernel checks for adjacent intervals of sums of three squares. -/

namespace ThreeSquareRanges

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem zero_12720_12751 : census 12720 12751=0 :=
  certify 12720 12751 112 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12752_12783 : census 12752 12783=0 :=
  certify 12752 12783 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12784_12815 : census 12784 12815=0 :=
  certify 12784 12815 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

theorem zero_12816_12847 : census 12816 12847=0 :=
  certify 12816 12847 113 0 (by decide) (by decide) (by decide) (by decide +kernel)

end ThreeSquareRanges
