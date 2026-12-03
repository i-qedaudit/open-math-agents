import SixDynamics

/-! Finite arithmetic certificates. The trusted checker and its soundness proof are in SixCertificate. -/

namespace SixCase03
open SixCertificate SixDynamics

private def c14 : Cert := (.pass (.dead [(1,1)]))
private def c21 : Cert := (.fork (.fork (.fork (.pass (.dead [(19,2),(14,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(15,1),(0,1)])) (.fork (.fork (.pass (.dead [(14,2),(4,2),(0,1)])) (.dead [(7,1),(0,1)])) (.fork (.fork (.pass (.dead [(7,2),(4,2),(0,1)])) (.dead [(8,1),(0,1)])) (.fork (.fork c14 (.dead [(9,1),(0,1)])) (.dead [(12,1),(0,1)])))))
private def c34 : Cert := (.pass (.dead [(4,2),(0,1)]))
private def c35 : Cert := (.fork c34 (.dead [(7,1),(0,1)]))
private def c36 : Cert := (.fork c14 (.dead [(8,1),(0,1)]))
private def c38 : Cert := (.fork c36 (.dead [(4,1),(0,1)]))
private def c39 : Cert := (.fork c35 c38)
private def c48 : Cert := (.fork c14 (.dead [(31,1),(0,1)]))
private def c57 : Cert := (.fork c48 (.dead [(29,1),(0,1)]))
private def c58 : Cert := (.fork (.dead [(0,1)]) c57)
private def c59 : Cert := (.fork (.dead [(27,1),(0,1)]) c58)
private def c60 : Cert := (.fork c59 (.dead [(0,1)]))
private def c62 : Cert := (.fork c60 (.dead [(25,1),(0,1)]))
private def c67 : Cert := (.pass (.pass (.fork (.fork (.fork (.dead [(35,1),(22,1),(0,1)]) (.fork (.fork (.dead [(37,1),(24,1),(3,1),(0,1)]) (.fork (.dead [(0,1)]) (.fork c48 (.dead [(39,1),(26,1),(0,1)])))) (.dead [(0,1)]))) c62) (.dead [(23,1),(0,1)]))))
private def c82 : Cert := (.fork (.dead [(0,1)]) (.fork (.fork (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass c67))))))))) (.dead [(20,1),(0,1)])) (.dead [(0,1)])) (.dead [(17,1),(0,1)])))
private def c96 : Cert := (.fork (.fork .stop (.dead [(0,1)])) (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.fork (.dead [(25,1),(12,1),(0,1)]) c82) (.dead [(2,1),(0,1)])) (.dead [(13,1),(0,1)]))))))))))))
private def c105 : Cert := (.fork (.fork c39 c39) (.fork (.fork (.fork (.pass (.expand (.fork (.fork c96 (.dead [(11,1),(0,1)])) (.dead [(11,1),(0,1)])))) (.dead [(7,1),(0,1)])) (.dead [(2,1),(0,1)])) (.dead [(4,1),(0,1)])))
private def c106 : Cert := (.fork (.fork c21 (.fork (.fork (.fork (.pass (.dead [(7,2),(6,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(19,2),(7,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(15,1),(0,1)])))) c105)
private def c128 : Cert := (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.dead [(23,1),(21,1),(0,1)]) c62) (.dead [(23,1),(0,1)]))))))))))))) (.dead [(20,1),(0,1)]))
private def c138 : Cert := (.pass (.pass (.pass (.pass (.fork (.fork (.fork (.dead [(25,1),(12,1),(0,1)]) (.fork (.dead [(15,1),(0,1)]) (.fork (.fork c128 (.dead [(17,1),(0,1)])) (.dead [(17,1),(0,1)])))) (.dead [(2,1),(0,1)])) (.dead [(13,1),(0,1)]))))))
private def c149 : Cert := (.fork (.pass (.expand (.fork (.fork (.fork (.fork .stop (.dead [(12,1),(0,1)])) (.pass (.pass (.pass (.pass (.pass c138)))))) (.dead [(11,1),(0,1)])) (.dead [(11,1),(0,1)])))) (.dead [(7,1),(0,1)]))
private def c152 : Cert := (.fork (.fork (.fork c35 (.fork c36 (.dead [(11,1),(0,1)]))) (.fork c35 (.fork c36 (.dead [(6,1),(2,1),(0,2)])))) (.fork (.fork c149 (.dead [(2,1),(0,1)])) (.dead [(4,1),(0,1)])))
private def c165 : Cert := (.pass (.dead [(9,1),(1,1)]))
private def c177 : Cert := (.pass (.dead [(7,1),(1,1)]))
private def c179 : Cert := (.pass (.dead [(8,1),(1,1)]))
private def c181 : Cert := (.fork c179 (.dead [(5,1),(0,1)]))
private def c182 : Cert := (.fork c177 c181)
private def c187 : Cert := (.fork (.fork (.pass (.dead [(5,1),(1,1)])) (.fork (.pass (.dead [(6,1),(1,1)])) (.dead [(3,1),(0,1)]))) (.fork (.dead [(2,1),(0,1)]) (.fork c182 (.fork (.fork c179 c179) (.dead [(4,1),(0,1)])))))
private def c189 : Cert := (.fork (.fork (.fork (.dead [(5,1),(2,1),(0,1)]) (.fork (.fork (.pass (.dead [(10,1),(1,1)])) (.dead [(8,1),(12,1),(4,1),(0,1)])) (.dead [(11,1),(0,1)]))) (.dead [(4,1),(1,2),(0,1)])) (.fork (.fork (.fork c165 (.dead [(7,1),(2,1),(0,1)])) (.dead [(2,1),(0,1)])) c187))
private def c200 : Cert := (.pass (.dead [(15,2),(6,1),(1,1)]))
private def c207 : Cert := (.fork (.fork (.dead [(2,1),(0,1)]) (.fork c182 (.fork (.fork c179 (.fork c165 (.dead [(6,1),(0,1)]))) (.dead [(4,1),(0,1)])))) (.fork (.fork c182 (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(14,2),(5,1),(1,1)])) (.fork c200 (.dead [(12,2),(3,1),(0,1)]))) (.dead [(10,1),(0,1)]))))
private def c213 : Cert := (.pass (.dead [(20,1),(9,1),(1,1)]))
private def c223 : Cert := (.pass (.dead [(21,1),(10,1),(1,1)]))
private def c231 : Cert := (.fork (.fork (.pass (.dead [(19,1),(8,1),(1,1)])) (.fork c213 (.dead [(17,1),(0,1)]))) (.fork (.fork (.pass (.dead [(9,1),(4,1),(1,1)])) (.fork (.pass (.dead [(10,1),(5,1),(1,1)])) (.dead [(2,1),(0,1)]))) (.fork (.fork c223 (.fork (.pass (.dead [(22,1),(11,1),(1,1)])) (.dead [(19,1),(0,1)]))) (.dead [(6,1),(0,1)]))))
private def c249 : Cert := (.fork (.fork (.fork (.pass (.dead [(8,1),(7,1),(6,1),(1,1)])) (.fork (.pass (.dead [(9,1),(8,1),(7,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(8,2),(7,2),(5,1),(1,1)])) (.fork (.pass (.dead [(9,2),(8,2),(6,1),(1,1)])) (.dead [(17,1),(0,1)]))) (.dead [(4,1),(3,1),(0,1)])))
private def c252 : Cert := (.pass (.dead [(7,2),(5,1),(4,2),(1,1)]))
private def c254 : Cert := (.pass (.dead [(8,2),(6,1),(5,2),(1,1)]))
private def c271 : Cert := (.fork (.fork (.fork c252 (.fork c254 (.dead [(2,1),(0,1)]))) (.fork (.fork c213 (.fork c223 (.dead [(18,1),(0,1)]))) (.dead [(4,1),(0,1)]))) (.fork (.fork c252 (.fork c254 (.dead [(3,1),(2,1),(0,1)]))) (.fork (.fork c200 (.fork (.pass (.dead [(16,2),(7,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(4,1),(0,1)]))))
private def c292 : Cert := (.fork (.fork (.pass (.dead [(14,2),(5,1),(4,2),(1,1)])) (.fork (.pass (.dead [(15,2),(6,1),(5,2),(1,1)])) (.dead [(2,1),(0,1)]))) (.fork (.fork (.pass (.dead [(20,1),(15,2),(7,1),(1,1)])) (.fork (.pass (.dead [(21,1),(16,2),(8,1),(1,1)])) (.dead [(18,1),(0,1)]))) (.dead [(11,1),(0,1)])))
private def c295 : Cert := (.fork (.fork (.fork (.dead [(14,1),(3,1),(0,1)]) c231) c249) (.fork c271 (.fork (.fork (.fork (.pass (.dead [(14,2),(6,2),(5,1),(1,1)])) (.fork (.pass (.dead [(15,2),(7,2),(6,1),(1,1)])) (.dead [(4,1),(3,1),(0,1)]))) (.dead [(2,1),(0,1)])) c292)))
private def c303 : Cert := (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork c106 (.fork c152 (.dead [(2,1),(0,1)]))) (.fork (.fork c189 c207) c295))))))))
private def c304 : Cert := (.pass c303)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case03 (p : Point) (hp : Holds p initialRows)
    (hi : Holds p (bound true::hist (2,-1) vars)) : ¬BadPath true p 13 ((2,-1),p) :=
  verified_task (2,-1) true c304 (by decide +kernel) p hp hi

end SixCase03
