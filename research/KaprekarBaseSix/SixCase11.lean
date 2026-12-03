import SixDynamics

/-! Finite arithmetic certificates. The trusted checker and its soundness proof are in SixCertificate. -/

namespace SixCase11
open SixCertificate SixDynamics

private def c12 : Cert := (.pass (.dead [(7,2),(0,1)]))
private def c15 : Cert := (.pass (.dead [(8,2),(0,1)]))
private def c19 : Cert := (.fork (.fork (.fork (.pass (.dead [(20,2),(4,2),(0,1)])) (.dead [(7,1),(0,1)])) (.fork (.fork (.pass (.dead [(21,2),(16,2),(0,1)])) (.dead [(8,1),(0,1)])) (.dead [(17,1),(0,1)]))) (.fork (.fork c12 (.dead [(7,1),(0,1)])) (.fork (.fork c15 (.dead [(8,1),(0,1)])) (.dead [(17,1),(0,1)]))))
private def c21 : Cert := (.pass (.dead [(20,2),(0,1)]))
private def c22 : Cert := (.fork c21 (.dead [(7,1),(0,1)]))
private def c43 : Cert := (.fork (.fork (.pass (.dead [(7,2),(4,2),(0,1)])) (.dead [(7,1),(0,1)])) (.fork (.fork (.pass (.dead [(16,2),(4,2),(0,1)])) (.dead [(8,1),(0,1)])) (.fork (.fork (.pass (.dead [(17,2),(9,2),(0,1)])) (.dead [(9,1),(0,1)])) (.fork (.fork (.pass (.dead [(18,2),(10,2),(0,1)])) (.dead [(10,1),(0,1)])) (.dead [(14,1),(0,1)])))))
private def c52 : Cert := (.pass (.dead [(4,2),(0,1)]))
private def c53 : Cert := (.fork c52 (.dead [(7,1),(0,1)]))
private def c54 : Cert := (.fork c12 (.dead [(8,1),(0,1)]))
private def c60 : Cert := (.pass (.dead [(0,1)]))
private def c61 : Cert := (.fork c60 (.dead [(7,1),(0,1)]))
private def c62 : Cert := (.fork c61 (.dead [(2,1),(0,1)]))
private def c66 : Cert := (.fork (.fork c19 (.fork (.fork c22 (.dead [(2,1),(0,1)])) c43)) (.fork (.fork (.fork (.fork (.pass (.dead [(8,2),(7,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(4,1),(3,1),(0,1)])) (.fork c53 (.fork c54 (.dead [(4,1),(0,1)])))) (.fork c62 (.dead [(10,1),(3,1),(0,1)]))))
private def c76 : Cert := (.fork (.fork (.fork c22 (.dead [(16,1),(0,1)])) (.fork c53 (.fork c54 (.fork (.fork c15 (.dead [(9,1),(0,1)])) (.dead [(6,1),(0,1)]))))) (.fork c62 (.dead [(2,1),(0,1)])))
private def c78 : Cert := (.pass (.dead [(1,1)]))
private def c79 : Cert := (.fork c78 (.dead [(8,1),(0,1)]))
private def c99 : Cert := (.fork (.fork (.dead [(30,1),(24,2),(19,1),(0,1)]) (.fork (.fork (.fork (.dead [(23,1),(0,1)]) (.fork (.dead [(0,1)]) (.fork (.fork c78 (.dead [(31,1),(0,1)])) (.dead [(25,1),(0,1)])))) (.dead [(0,1)])) (.dead [(21,1),(0,1)]))) (.dead [(19,1),(0,1)]))
private def c116 : Cert := (.fork (.fork (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass c99))))))))))) (.dead [(20,1),(0,1)])) (.dead [(24,1),(0,1)])) (.dead [(13,1),(0,1)]))
private def c128 : Cert := (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.fork (.dead [(21,1),(15,1),(10,1),(0,1)]) (.fork (.dead [(22,1),(0,1)]) c116)) (.dead [(2,1),(0,1)])) (.dead [(9,1),(0,1)]))))))))))
private def c138 : Cert := (.fork (.fork (.pass (.expand (.fork (.fork (.fork (.fork .stop (.dead [(19,1),(0,1)])) (.pass c128)) (.dead [(7,1),(0,1)])) (.dead [(11,1),(0,1)])))) (.dead [(7,1),(0,1)])) (.fork c79 (.dead [(2,1),(0,1)])))
private def c146 : Cert := (.fork c76 (.fork (.fork (.fork c61 (.fork c79 (.dead [(4,1),(0,1)]))) c138) (.fork (.dead [(4,1),(1,2),(0,1)]) (.fork (.dead [(5,1),(2,1),(0,1)]) (.fork c79 (.dead [(17,1),(0,1)]))))))
private def c149 : Cert := (.pass (.dead [(9,1),(1,1)]))
private def c151 : Cert := (.pass (.dead [(11,1),(4,1),(1,1)]))
private def c152 : Cert := (.fork c151 (.dead [(7,1),(0,1)]))
private def c153 : Cert := (.fork c149 c152)
private def c155 : Cert := (.pass (.dead [(10,1),(1,1)]))
private def c157 : Cert := (.pass (.dead [(11,1),(1,1)]))
private def c158 : Cert := (.fork c157 (.dead [(8,1),(0,1)]))
private def c159 : Cert := (.fork c155 c158)
private def c165 : Cert := (.pass (.dead [(5,1),(4,2),(1,1)]))
private def c174 : Cert := (.fork (.fork (.dead [(4,1),(0,1)]) (.fork c153 (.fork c159 (.dead [(6,1),(0,1)])))) (.fork (.fork c153 (.dead [(2,1),(0,1)])) (.fork (.fork c165 (.fork (.pass (.dead [(6,1),(5,2),(1,1)])) (.dead [(3,1),(2,2),(0,1)]))) (.fork c159 (.dead [(17,1),(0,1)])))))
private def c177 : Cert := (.pass (.dead [(9,1),(3,1),(1,1)]))
private def c179 : Cert := (.pass (.dead [(12,1),(5,1),(1,1)]))
private def c180 : Cert := (.fork c179 (.dead [(7,1),(0,1)]))
private def c181 : Cert := (.fork c177 c180)
private def c182 : Cert := (.fork c149 c181)
private def c186 : Cert := (.pass (.dead [(12,1),(1,1)]))
private def c206 : Cert := (.fork (.fork c165 (.fork c177 (.fork (.pass (.dead [(7,1),(6,2),(1,1)])) (.dead [(7,1),(0,1)])))) (.fork (.dead [(5,1),(1,1),(0,1)]) (.fork (.fork c157 (.fork c186 (.dead [(10,1),(7,1),(4,1),(1,1),(0,1)]))) (.dead [(6,1),(0,1)]))))
private def c208 : Cert := (.fork (.fork (.dead [(4,1),(0,1)]) (.fork c182 (.fork (.fork c155 (.fork (.pass (.dead [(10,1),(3,1),(1,1)])) (.fork c186 (.dead [(8,1),(0,1)])))) (.dead [(12,1),(0,1)])))) (.fork (.fork c182 (.dead [(2,1),(0,1)])) c206))
private def c241 : Cert := (.fork (.fork (.pass (.dead [(7,2),(5,1),(4,2),(1,1)])) (.fork (.pass (.dead [(8,2),(5,1),(3,1),(1,1)])) (.fork (.pass (.dead [(17,1),(9,2),(6,1),(1,1)])) (.dead [(6,1),(3,1),(0,1)])))) (.fork (.fork (.pass (.dead [(16,1),(8,2),(7,2),(5,1),(1,1)])) (.fork (.pass (.dead [(9,2),(8,2),(6,1),(3,1),(1,1)])) (.fork (.pass (.dead [(18,1),(10,2),(9,1),(1,1)])) (.dead [(7,1),(6,1),(0,1)])))) (.dead [(4,1),(0,1)])))
private def c263 : Cert := (.fork (.fork (.fork (.pass (.dead [(20,1),(15,1),(7,1),(1,1)])) (.fork (.pass (.dead [(21,1),(8,1),(3,1),(1,1)])) (.fork (.pass (.dead [(22,1),(17,1),(9,1),(1,1)])) (.dead [(19,1),(0,1)])))) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(20,2),(15,2),(5,1),(1,1)])) (.fork (.pass (.dead [(21,2),(6,1),(3,2),(1,1)])) (.fork (.pass (.dead [(22,2),(17,2),(7,1),(1,1)])) (.dead [(19,1),(0,1)])))) (.dead [(11,1),(0,1)])))
private def c265 : Cert := (.fork c208 (.fork (.fork (.fork (.fork (.pass (.dead [(15,2),(7,2),(5,1),(1,1)])) (.fork (.pass (.dead [(8,2),(6,1),(3,2),(1,1)])) (.fork (.pass (.dead [(17,2),(9,2),(7,1),(1,1)])) (.dead [(14,1),(6,1),(4,1),(0,1)])))) (.dead [(11,1),(0,1)])) c241) c263))
private def c270 : Cert := (.pass (.pass (.pass (.fork (.fork c66 c146) (.fork (.fork (.dead [(2,1),(0,1)]) c174) c265)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case11 (p : Point) (hp : Holds p initialRows)
    (hi : Holds p (bound true::hist (-2,1) vars)) : ¬BadPath true p 13 ((-2,1),p) :=
  verified_task (-2,1) true c270 (by decide +kernel) p hp hi

end SixCase11
