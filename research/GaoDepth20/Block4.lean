import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_30 : treeCount 15 (2,2) (2,2) (2,2) = 32768 :=
  by decide +kernel

theorem entries_31 : treeCount 15 (20,3) (2,1) (20,3) = 3260 :=
  by decide +kernel

theorem entries_33 : treeCount 15 (13,3) (4,2) (13,3) = 17917 :=
  by decide +kernel

theorem entries_34 : treeCount 15 (80,4) (26,3) (80,4) = 17685 :=
  by decide +kernel

end GaoFiniteCertificate
