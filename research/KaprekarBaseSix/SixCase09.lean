import SixDynamics

/-! Finite arithmetic certificates. The trusted checker and its soundness proof are in SixCertificate. -/

namespace SixCase09
open SixCertificate SixDynamics

private def c7 : Cert := (.pass (.dead [(7,2),(0,1)]))
private def c21 : Cert := (.fork (.fork (.fork (.pass (.dead [(19,2),(14,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(15,1),(0,1)])) (.fork (.fork c7 (.dead [(7,1),(0,1)])) (.fork (.fork (.pass (.dead [(8,2),(0,1)])) (.dead [(8,1),(0,1)])) (.fork (.fork (.pass (.dead [(9,2),(0,1)])) (.dead [(9,1),(0,1)])) (.dead [(12,1),(0,1)])))))
private def c34 : Cert := (.pass (.dead [(4,2),(0,1)]))
private def c35 : Cert := (.fork c34 (.dead [(7,1),(0,1)]))
private def c37 : Cert := (.pass (.dead [(15,2),(0,1)]))
private def c38 : Cert := (.fork c37 (.dead [(8,1),(0,1)]))
private def c42 : Cert := (.fork c7 (.dead [(8,1),(0,1)]))
private def c47 : Cert := (.pass (.dead [(0,1)]))
private def c48 : Cert := (.fork c47 (.dead [(7,1),(0,1)]))
private def c49 : Cert := (.fork c48 (.dead [(2,1),(0,1)]))
private def c67 : Cert := (.pass (.dead [(1,1)]))
private def c69 : Cert := (.fork c67 (.dead [(22,1),(0,1)]))
private def c73 : Cert := (.fork (.fork (.fork (.pass (.expand (.fork (.fork (.fork (.fork .stop (.dead [(27,4),(15,1),(0,1)])) (.dead [(26,3),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(25,1),(0,1)])))) (.dead [(21,1),(0,1)])) (.dead [(19,1),(0,1)])) (.fork (.dead [(1,2),(0,3)]) (.fork c69 (.dead [(1,1),(0,2)]))))
private def c86 : Cert := (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.dead [(3,1),(0,1)]) (.fork (.fork c73 (.dead [(4,1),(0,1)])) (.dead [(3,1),(0,2)]))) (.dead [(1,1),(0,2)]))))))))))
private def c105 : Cert := (.fork (.fork (.fork (.pass (.expand (.fork (.fork (.fork (.fork .stop (.dead [(26,4),(11,1),(0,1)])) (.dead [(35,2),(25,6),(20,2),(0,1)])) (.dead [(34,3),(19,3),(9,3),(0,2)])) (.dead [(24,1),(0,1)])))) (.dead [(20,1),(0,1)])) (.dead [(28,1),(18,3),(13,1),(0,1)])) (.dead [(27,3),(12,3),(2,3),(0,2)]))
private def c118 : Cert := (.fork c67 (.dead [(21,1),(0,1)]))
private def c121 : Cert := (.fork (.fork (.fork (.pass (.expand (.fork (.fork (.fork (.fork .stop (.dead [(26,4),(0,1)])) (.dead [(25,2),(10,1),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(24,1),(0,1)])))) (.dead [(20,1),(0,1)])) (.dead [(18,1),(0,1)])) (.fork (.dead [(1,2),(0,3)]) (.fork c118 (.dead [(4,1),(0,1)]))))
private def c125 : Cert := (.fork c67 (.dead [(31,1),(0,1)]))
private def c134 : Cert := (.pass (.pass (.fork (.fork (.dead [(34,2),(19,2),(8,3),(0,2)]) (.fork (.fork (.fork (.dead [(23,1),(0,1)]) (.fork (.dead [(0,1)]) (.fork c125 (.dead [(25,1),(0,1)])))) (.dead [(0,1)])) (.dead [(21,1),(0,1)]))) (.dead [(19,1),(0,1)]))))
private def c148 : Cert := (.fork c121 (.fork (.fork (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass c134))))))))) (.dead [(20,1),(0,1)])) (.dead [(2,1),(0,1)])) (.dead [(13,1),(0,1)])))
private def c159 : Cert := (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork (.fork (.fork (.fork (.dead [(26,1),(16,3),(11,1),(0,1)]) c105) c148) (.dead [(2,1),(0,1)])) (.dead [(9,1),(0,1)]))))))))))
private def c168 : Cert := (.fork c67 (.dead [(8,1),(0,1)]))
private def c171 : Cert := (.fork (.fork (.pass (.expand (.fork (.fork (.fork (.fork .stop (.pass c86)) (.pass c159)) (.dead [(7,1),(0,1)])) (.dead [(11,1),(0,1)])))) (.dead [(7,1),(0,1)])) (.fork c168 (.dead [(16,1),(0,1)])))
private def c174 : Cert := (.fork (.fork c21 (.fork (.fork (.fork (.pass (.dead [(7,2),(6,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(19,2),(7,2),(0,1)])) (.dead [(7,1),(0,1)])) (.dead [(15,1),(0,1)])))) (.fork (.fork (.fork c35 (.fork c38 (.dead [(4,1),(0,1)]))) (.fork c35 (.fork c42 (.dead [(4,1),(0,1)])))) (.fork c49 c171)))
private def c194 : Cert := (.pass (.pass (.fork (.fork (.dead [(3,1),(0,1)]) (.fork (.fork (.fork (.dead [(18,3),(17,2),(0,1)]) (.fork (.dead [(19,2),(18,1),(0,1)]) (.fork c69 (.dead [(20,1),(19,1),(0,1)])))) (.dead [(4,1),(0,1)])) (.dead [(15,1),(3,1),(0,2)]))) (.dead [(13,1),(1,1),(0,2)]))))
private def c225 : Cert := (.fork (.fork (.dead [(25,1),(20,1),(9,1),(0,1)]) (.fork (.fork (.dead [(23,1),(0,1)]) (.fork (.dead [(0,1)]) (.fork c125 (.dead [(29,1),(24,1),(13,1),(0,1)])))) (.dead [(0,1)]))) (.fork (.fork (.fork (.dead [(22,1),(15,1),(0,2)]) (.fork (.dead [(0,1)]) (.fork c125 (.dead [(24,1),(17,1),(0,2)])))) (.dead [(0,1)])) (.dead [(20,1),(13,1),(0,2)])))
private def c240 : Cert := (.fork (.fork (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.fork c225 (.dead [(18,1),(11,1),(0,2)]))))))))))))) (.dead [(20,1),(0,1)])) (.dead [(2,1),(0,1)]))
private def c247 : Cert := (.fork (.fork (.fork (.dead [(15,3),(14,1),(10,1),(0,1)]) (.fork (.fork (.dead [(17,3),(16,2),(0,1)]) (.fork (.dead [(18,2),(17,1),(0,1)]) (.fork c118 (.dead [(19,3),(18,1),(14,1),(0,1)])))) (.fork c240 (.dead [(12,1),(5,1),(0,2)])))) (.dead [(2,1),(0,1)])) (.dead [(8,1),(1,1),(0,2)]))
private def c257 : Cert := (.fork (.fork .stop (.pass (.pass (.pass (.pass (.pass (.pass (.pass c194)))))))) (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass (.pass c247))))))))))
private def c267 : Cert := (.fork (.fork (.fork c35 (.fork c38 (.dead [(11,1),(0,1)]))) (.fork c35 (.fork c42 (.dead [(3,1),(2,1),(0,1)])))) (.fork c49 (.fork (.fork (.pass (.expand (.fork (.fork c257 (.dead [(7,1),(0,1)])) (.dead [(11,1),(0,1)])))) (.dead [(7,1),(0,1)])) (.fork c168 (.dead [(6,1),(0,1)])))))
private def c272 : Cert := (.pass (.dead [(9,1),(1,1)]))
private def c286 : Cert := (.fork (.fork c272 (.dead [(7,1),(4,1),(0,1)])) (.fork (.dead [(6,1),(0,1)]) (.fork (.fork (.pass (.dead [(11,1),(1,1)])) (.dead [(9,1),(6,1),(0,1)])) (.fork (.fork (.pass (.dead [(12,1),(1,1)])) (.dead [(10,1),(7,1),(0,1)])) (.dead [(8,1),(0,1)])))))
private def c290 : Cert := (.pass (.dead [(7,1),(1,1)]))
private def c292 : Cert := (.pass (.dead [(8,1),(1,1)]))
private def c294 : Cert := (.fork c292 (.dead [(5,1),(0,1)]))
private def c295 : Cert := (.fork c290 c294)
private def c303 : Cert := (.pass (.dead [(14,2),(5,1),(1,1)]))
private def c305 : Cert := (.pass (.dead [(15,2),(6,1),(1,1)]))
private def c312 : Cert := (.fork (.fork (.dead [(2,1),(0,1)]) (.fork c295 (.fork (.fork c292 (.fork c272 (.dead [(6,1),(0,1)]))) (.dead [(4,1),(0,1)])))) (.fork (.fork c295 (.dead [(2,1),(0,1)])) (.fork (.fork c303 (.fork c305 (.dead [(12,2),(3,1),(0,1)]))) (.dead [(10,1),(0,1)]))))
private def c318 : Cert := (.pass (.dead [(20,1),(9,1),(1,1)]))
private def c329 : Cert := (.pass (.dead [(21,1),(10,1),(1,1)]))
private def c336 : Cert := (.fork (.fork (.pass (.dead [(19,1),(8,1),(1,1)])) (.fork c318 (.dead [(17,1),(0,1)]))) (.fork (.fork (.pass (.dead [(9,1),(4,1),(1,1)])) (.fork (.pass (.dead [(10,1),(5,1),(1,1)])) (.dead [(2,1),(0,1)]))) (.fork (.fork c329 (.fork (.pass (.dead [(22,1),(11,1),(1,1)])) (.dead [(19,1),(0,1)]))) (.dead [(6,1),(0,1)]))))
private def c354 : Cert := (.fork (.fork (.fork (.pass (.dead [(8,1),(7,1),(6,1),(1,1)])) (.fork (.pass (.dead [(9,1),(8,1),(7,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(2,1),(0,1)])) (.fork (.fork (.pass (.dead [(8,2),(7,2),(5,1),(1,1)])) (.fork (.pass (.dead [(9,2),(8,2),(6,1),(1,1)])) (.dead [(17,1),(0,1)]))) (.dead [(4,1),(3,1),(0,1)])))
private def c374 : Cert := (.fork (.fork (.fork (.pass (.dead [(8,1),(4,1),(1,1)])) (.fork (.pass (.dead [(9,1),(5,1),(1,1)])) (.dead [(2,1),(0,1)]))) (.fork (.fork c318 (.fork c329 (.dead [(18,1),(0,1)]))) (.dead [(4,1),(0,1)]))) (.fork (.fork c303 (.fork c305 (.dead [(3,1),(2,1),(0,1)]))) (.fork (.fork c305 (.fork (.pass (.dead [(16,2),(7,1),(1,1)])) (.dead [(5,1),(4,1),(0,1)]))) (.dead [(4,1),(0,1)]))))
private def c395 : Cert := (.fork (.fork (.pass (.dead [(14,2),(5,1),(4,2),(1,1)])) (.fork (.pass (.dead [(15,2),(6,1),(5,2),(1,1)])) (.dead [(2,1),(0,1)]))) (.fork (.fork (.pass (.dead [(20,1),(15,2),(7,1),(1,1)])) (.fork (.pass (.dead [(21,1),(16,2),(8,1),(1,1)])) (.dead [(18,1),(0,1)]))) (.dead [(11,1),(0,1)])))
private def c398 : Cert := (.fork (.fork (.fork (.dead [(14,1),(3,1),(0,1)]) c336) c354) (.fork c374 (.fork (.fork (.fork (.pass (.dead [(14,2),(6,2),(5,1),(1,1)])) (.fork (.pass (.dead [(15,2),(7,2),(6,1),(1,1)])) (.dead [(4,1),(3,1),(0,1)]))) (.dead [(2,1),(0,1)])) c395)))
private def c402 : Cert := (.pass (.pass (.fork (.fork c174 (.fork c267 (.dead [(2,1),(0,1)]))) (.fork (.fork (.fork (.dead [(8,1),(3,1),(0,1)]) (.fork (.dead [(4,1),(0,1)]) c286)) c312) c398))))
private def c403 : Cert := (.pass c402)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case09 (p : Point) (hp : Holds p initialRows)
    (hi : Holds p (bound true::hist (1,-3) vars)) : ¬BadPath true p 13 ((1,-3),p) :=
  verified_task (1,-3) true c403 (by decide +kernel) p hp hi

end SixCase09
