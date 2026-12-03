import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_0 : treeCount 15 (2,3) (0,0) (2,3) = 402 :=
  by decide +kernel

theorem entries_1 : treeCount 15 (5,2) (2,1) (5,2) = 7556 :=
  by decide +kernel

theorem entries_3 : treeCount 15 (26,4) (1,1) (26,4) = 947 :=
  by decide +kernel

theorem entries_4 : treeCount 15 (22,3) (8,2) (22,3) = 5540 :=
  by decide +kernel

end GaoFiniteCertificate
