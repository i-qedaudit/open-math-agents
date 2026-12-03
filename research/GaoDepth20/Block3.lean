import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_23 : treeCount 15 (1,2) (2,3) (1,2) = 7556 :=
  by decide +kernel

theorem entries_24 : treeCount 15 (17,3) (5,2) (17,3) = 17685 :=
  by decide +kernel

theorem entries_26 : treeCount 15 (1,1) (26,4) (1,1) = 947 :=
  by decide +kernel

theorem entries_27 : treeCount 15 (8,2) (22,3) (8,2) = 5540 :=
  by decide +kernel

end GaoFiniteCertificate
