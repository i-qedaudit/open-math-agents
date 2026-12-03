import SixDynamics

/-! Finite arithmetic certificates. The trusted checker and its soundness proof are in SixCertificate. -/

namespace SixCase01
open SixCertificate SixDynamics

private def c3 : Cert := (.pass (.dead [(4,2),(0,1)]))
private def c5 : Cert := (.fork c3 (.dead [(11,1),(0,1)]))
private def c8 : Cert := (.pass (.dead [(1,1)]))
private def c10 : Cert := (.fork c8 (.dead [(13,1),(0,1)]))
private def c16 : Cert := (.fork c8 (.dead [(12,1),(0,1)]))
private def c24 : Cert := (.fork (.fork (.fork (.fork c5 (.fork (.dead [(1,1),(0,1)]) (.fork c10 (.dead [(9,1),(0,1)])))) (.fork c5 (.fork c16 (.dead [(7,1),(2,1),(0,1)])))) (.dead [(4,1),(0,1)])) (.dead [(5,1),(0,1)]))
private def c38 : Cert := (.pass (.dead [(23,2),(4,2),(0,1)]))
private def c40 : Cert := (.fork c38 (.dead [(10,1),(0,1)]))
private def c41 : Cert := (.fork c38 (.dead [(11,1),(0,1)]))
private def c50 : Cert := (.pass (.dead [(7,2),(4,2),(0,1)]))
private def c57 : Cert := (.fork (.fork c40 (.fork c41 (.fork (.dead [(1,1),(0,1)]) (.fork (.dead [(3,1),(0,1)]) (.fork (.pass (.dead [(25,2),(26,2),(0,1)])) (.dead [(13,1),(0,1)])))))) (.fork c40 (.fork (.fork c50 (.dead [(11,1),(0,1)])) (.fork (.dead [(1,1),(0,1)]) (.fork c10 (.dead [(5,1),(4,1),(0,1)]))))))
private def c69 : Cert := (.fork c57 (.fork (.fork (.fork (.pass (.dead [(7,2),(6,2),(0,1)])) (.dead [(10,1),(0,1)])) (.dead [(2,1),(0,1)])) (.fork (.fork c50 (.dead [(10,1),(0,1)])) (.fork c41 (.fork c16 (.dead [(5,2),(4,2),(0,2)]))))))
private def c83 : Cert := (.fork c8 (.dead [(21,1),(0,1)]))
private def c99 : Cert := (.fork (.fork (.fork (.dead [(1,1),(0,1)]) (.fork (.dead [(2,1),(0,1)]) (.fork (.fork c8 (.dead [(22,1),(0,1)])) (.dead [(6,1),(0,1)])))) (.fork (.dead [(0,1)]) (.fork c83 (.dead [(2,1),(0,1)])))) (.dead [(0,1)]))
private def c102 : Cert := (.fork (.fork (.fork (.dead [(10,1),(0,1)]) (.fork (.fork (.dead [(12,1),(3,1),(0,1)]) (.fork (.dead [(0,1)]) (.fork c83 (.dead [(14,1),(0,1)])))) (.dead [(0,1)]))) (.fork c99 (.dead [(14,1),(0,1)]))) (.dead [(12,1),(0,1)]))
private def c116 : Cert := (.fork (.fork (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass c102))))))))))) (.dead [(10,1),(0,1)])) (.dead [(2,1),(0,1)])) (.dead [(6,1),(0,1)]))
private def c117 : Cert := (.fork (.fork (.fork (.fork (.pass (.dead [(10,2),(7,2),(0,1)])) (.dead [(10,1),(0,1)])) (.dead [(6,1),(3,1),(0,1)])) (.fork (.fork c3 (.dead [(10,1),(0,1)])) (.fork (.fork c8 (.dead [(11,1),(0,1)])) (.dead [(4,1),(0,1)])))) c116)
private def c130 : Cert := (.fork (.fork .stop (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.dead [(3,1),(0,1)]) c24) (.dead [(3,1),(0,1)])))))))))))) (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.fork c69 c117) (.dead [(2,1),(0,1)])) (.dead [(2,1),(0,1)]))))))))))))
private def c132 : Cert := (.pass (.dead [(10,1),(1,1)]))
private def c141 : Cert := (.pass (.dead [(12,1),(1,1)]))
private def c147 : Cert := (.fork (.dead [(5,1),(0,1)]) (.fork (.fork c132 (.fork (.pass (.dead [(13,1),(4,1),(1,1)])) (.dead [(8,1),(0,1)]))) (.fork (.fork (.pass (.dead [(11,1),(1,1)])) (.fork c141 (.dead [(9,1),(0,1)]))) (.dead [(7,1),(0,1)]))))
private def c164 : Cert := (.pass (.dead [(13,1),(1,1)]))
private def c171 : Cert := (.fork (.fork (.pass (.dead [(5,1),(4,2),(1,1)])) (.fork (.pass (.dead [(6,1),(5,2),(1,1)])) (.dead [(3,1),(2,2),(0,1)]))) (.fork (.dead [(1,1),(0,1)]) (.fork (.fork c141 (.fork c164 (.dead [(10,1),(0,1)]))) (.fork (.fork c164 c164) (.dead [(9,1),(0,1)])))))
private def c192 : Cert := (.fork (.fork c132 (.fork (.pass (.dead [(9,1),(3,1),(1,1)])) (.fork (.pass (.dead [(14,1),(5,1),(1,1)])) (.dead [(7,1),(0,1)])))) (.fork (.fork (.pass (.dead [(9,1),(4,1),(1,1)])) (.fork (.pass (.dead [(10,1),(5,1),(1,1)])) (.dead [(2,1),(0,1)]))) (.fork (.fork c141 (.fork (.dead [(3,1),(0,1)]) c164)) (.dead [(6,1),(0,1)]))))
private def c209 : Cert := (.fork (.fork (.fork (.pass (.dead [(8,1),(7,1),(6,1),(1,1)])) (.fork (.pass (.dead [(9,1),(8,1),(7,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(8,2),(7,2),(5,1),(1,1)])) (.fork (.pass (.dead [(9,2),(8,2),(6,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(4,1),(3,1),(0,1)])))
private def c212 : Cert := (.pass (.dead [(7,2),(5,1),(4,2),(1,1)]))
private def c214 : Cert := (.pass (.dead [(8,2),(6,1),(5,2),(1,1)]))
private def c226 : Cert := (.fork (.fork c212 (.fork c214 (.dead [(2,1),(0,1)]))) (.fork (.fork (.pass (.dead [(22,1),(8,2),(7,1),(1,1)])) (.fork (.dead [(3,1),(0,1)]) (.fork (.pass (.dead [(24,1),(10,2),(9,1),(1,1)])) (.dead [(7,1),(6,1),(0,1)])))) (.dead [(4,1),(0,1)])))
private def c238 : Cert := (.fork c226 (.fork (.fork c212 (.fork c214 (.dead [(3,1),(2,1),(0,1)]))) (.fork (.fork (.pass (.dead [(8,2),(7,2),(6,1),(1,1)])) (.fork (.pass (.dead [(9,2),(8,2),(7,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(4,1),(0,1)]))))
private def c262 : Cert := (.fork (.fork (.pass (.dead [(22,1),(7,1),(4,2),(1,1)])) (.fork (.dead [(3,1),(0,1)]) (.fork (.pass (.dead [(24,1),(9,1),(6,2),(1,1)])) (.dead [(3,1),(0,1)])))) (.fork (.dead [(1,1),(0,1)]) (.fork (.dead [(3,1),(0,1)]) (.fork c164 .stop))))
private def c264 : Cert := (.fork (.fork (.fork (.pass (.dead [(7,2),(5,1),(1,1)])) (.fork (.pass (.dead [(8,2),(6,1),(1,1)])) (.dead [(4,1),(3,1),(0,1)]))) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(22,2),(5,1),(4,2),(1,1)])) (.fork (.pass (.dead [(23,2),(6,1),(5,2),(1,1)])) (.dead [(2,1),(0,1)]))) c262))
private def c267 : Cert := (.fork (.fork (.dead [(3,1),(0,1)]) (.fork c147 (.fork (.fork (.fork (.pass (.dead [(6,2),(5,1),(1,1)])) (.fork (.pass (.dead [(7,2),(6,1),(1,1)])) (.dead [(4,2),(3,1),(0,1)]))) (.dead [(2,1),(0,1)])) c171))) (.fork (.fork (.fork (.dead [(5,1),(0,1)]) c192) c209) (.fork c238 c264)))
private def c280 : Cert := (.expand (.fork (.fork c130 (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.dead [(1,1),(0,1)]) c267))))))))))) (.dead [(1,1),(0,1)])))
private def c281 : Cert := (.pass c280)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case01 (p : Point) (hp : Holds p initialRows)
    (hi : Holds p (bound true::hist (0,0) vars)) : ¬BadPath true p 13 ((0,0),p) :=
  verified_task (0,0) true c281 (by decide +kernel) p hp hi

end SixCase01
