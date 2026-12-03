import research.CollatzNeighborPrefixes

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem entries_7 : treeCount 17 (2,1) (2,1) (2,1) = 131072 :=
  by decide +kernel

theorem entries_9 : treeCount 16 (2,2) (2,2) (2,2) = 65536 :=
  by decide +kernel

theorem entries_10 : treeCount 15 (10,3) (1,1) (10,3) = 3829 :=
  by decide +kernel

theorem entries_11 : treeCount 15 (71,4) (8,2) (71,4) = 3053 :=
  by decide +kernel

end GaoFiniteCertificate
