import OMAReductions.R_oeis_a290281_R1_H1_R1_H1_R1
import Mathlib
/-!
# Six-prime exclusion for OEIS A290281

For the four-prime prefix P and its totient F, a six-prime counterexample with
suffix (gx+1,gy+1) would satisfy Axy=P(x+y)+h, h=(P-1)/g. Thus P<Ax<2P.
There are 61 possible prefixes and the kernel checks the remaining integer intervals.
The proof uses the exact gcd in the Carmichael exponent; no size bound on n is assumed.
-/
namespace SixCarmichael

private def divisorsOf (n : ℕ) : List ℕ :=
  (n.primeFactorsList.sublists.map List.prod).eraseDups

private def cleared (P L h g K A x : ℕ) : Bool :=
  let z := A*x-P
  let N := P*x+h
  if N%z != 0 then true else
  let y := N/z
  decide (y ≤ x ∨ x.gcd y ≠ 1 ∨ K ≠ L / L.gcd (g*x*y))

private def window (P L h g K A s : ℕ) : Bool :=
  let lo := max (P/A+1) ((s-1)/g+1)
  let hi := (2*P-1)/A
  let len := hi+1-lo
  (List.range ((len+31)/32)).all fun block =>
    (List.range 32).all fun i =>
      let x := lo+32*block+i
      decide (hi < x) || cleared P L h g K A x

private def search (P F L s : ℕ) : Bool :=
  (divisorsOf (P-1)).all fun g =>
    (g%2 != 0) || (divisorsOf (L / L.gcd g)).all fun K =>
      let A := g*(2*F)+K-g*P
      decide (A=0 ∨ A.gcd P ≠ 1) || window P L ((P-1)/g) g K A s

private lemma divisor_mem {a n : ℕ} (da : a ∣ n) (pn : 0 < n) (pa : 0 < a) : a ∈ divisorsOf n := by
  apply List.mem_eraseDups.mpr
  refine List.mem_map.mpr ⟨a.primeFactorsList, ?_, Nat.prod_primeFactorsList pa.ne'⟩
  exact List.mem_sublists.mpr (Nat.primeFactorsList_sublist_of_dvd da pn.ne')

private theorem table_excludes {P F L s g K A x y : ℕ}
    (pass : search P F L s = true) (pm : 1<P) (gpos : 0<g) (gd : g ∣ P-1) (even : g%2=0)
    (lpos : 0<L/L.gcd g) (kpos : 0<K) (kd : K ∣ L/L.gcd g)
    (aval : A = g*(2*F)+K-g*P) (apos : 0<A) (acop : A.gcd P=1)
    (lt : P<A*x) (hi : A*x<2*P) (ordered : s<g*x+1) (sp : 0<s) (xy : x<y)
    (identity : (A*x-P)*y=P*x+(P-1)/g) (cop : x.gcd y=1) (trueK : K=L/L.gcd (g*x*y)) : False := by
  obtain l1 := List.all_eq_true.mp pass g (divisor_mem gd (Nat.sub_pos_of_lt pm) gpos)
  simp only [even, bne_self_eq_false, Bool.false_or] at l1
  obtain l2 := List.all_eq_true.mp l1 K (divisor_mem kd lpos kpos)
  simp only [←aval, Nat.ne_of_gt apos, acop] at l2
  change window P L ((P-1)/g) g K A s = true at l2
  let lo := max (P/A+1) ((s-1)/g+1)
  let high := (2*P-1)/A
  have lox : lo ≤ x := by
    apply max_le
    · apply Nat.succ_le_of_lt
      exact (Nat.div_lt_iff_lt_mul apos).mpr (by simpa [Nat.mul_comm] using lt)
    · apply Nat.succ_le_of_lt
      exact (Nat.div_lt_iff_lt_mul gpos).mpr (by rw [Nat.mul_comm]; omega)
  have hix : x ≤ high := (Nat.le_div_iff_mul_le apos).mpr (by rw [Nat.mul_comm]; omega)
  let block := (x-lo)/32
  let offset := (x-lo)%32
  have index : lo+32*block+offset=x := by
    have h := Nat.div_add_mod (x-lo) 32
    dsimp [block,offset]; omega
  have bl : block<(high+1-lo+31)/32 := by dsimp [block]; omega
  have off : offset<32 := Nat.mod_lt _ (by decide)
  have one := List.all_eq_true.mp l2 block (List.mem_range.mpr bl)
  have two := List.all_eq_true.mp one offset (List.mem_range.mpr off)
  change (decide (high<lo+32*block+offset) || cleared P L ((P-1)/g) g K A (lo+32*block+offset))=true at two
  rw [index] at two
  simp only [Nat.not_lt.mpr hix, decide_false, Bool.false_or] at two
  have zp : 0 < A*x-P := Nat.sub_pos_of_lt lt
  have md : (P*x+(P-1)/g)%(A*x-P)=0 := Nat.mod_eq_zero_of_dvd ⟨y,identity.symm⟩
  have quot : (P*x+(P-1)/g)/(A*x-P)=y := by rw [←identity,Nat.mul_div_cancel_left _ zp]
  simp [cleared,md,quot,Nat.not_le_of_lt xy,cop,trueK] at two
private theorem no_extension {P F L s u v : ℕ} (pass : search P F L s = true)
    (pm : 1<P) (pl : 0<L) (sp : 0<s) (pu : 0<u) (sq : s<u+1) (uv : u<v)
    (eu : 2∣u) (ev : 2∣v) (ku : u∣P*(u+1)*(v+1)-1)
    (target : P*(u+1)*(v+1) = 2*F*u*v+L.lcm (u.lcm v)+1) : False := by
  let g := u.gcd v
  let x := u/g
  let y := v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ pu
  have ux : g*x=u := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left _ _)
  have vy : g*y=v := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right _ _)
  have xp : 0<x := Nat.div_pos (Nat.le_of_dvd pu (Nat.gcd_dvd_left _ _)) gp
  have xy : x<y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    simpa only [ux,vy] using uv
  have cop : x.Coprime y := Nat.coprime_div_gcd_div_gcd gp
  have split : P*(u+1)*(v+1)-1=g*(P*x*(g*y)+P*x+P*y)+(P-1) := by
    apply Nat.succ.inj
    change _ + 1 = _ + 1
    rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.mul_pos (by omega : 0<P) (Nat.succ_pos u)) (Nat.succ_pos v)))]
    have add : P-1+1=P := Nat.sub_add_cancel (by omega)
    rw [Nat.add_assoc,add,←ux,←vy]
    simp only [Nat.succ_eq_add_one]
    ring
  have gwhole : g∣P*(u+1)*(v+1)-1 := (Nat.gcd_dvd_left _ _).trans ku
  rw [split] at gwhole
  have gd : g∣P-1 := (Nat.dvd_add_right (dvd_mul_right g _)).mp gwhole
  let h := (P-1)/g
  have gh : g*h=P-1 := Nat.mul_div_cancel_left' gd
  have pref : P=g*h+1 := by omega
  let K := L/L.gcd (g*x*y)
  have gxyd : g ∣ g*x*y := dvd_mul_of_dvd_left (dvd_mul_right g x) y
  have common : L.gcd g ∣ L.gcd (g*x*y) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans gxyd)
  have kd : K ∣ L/L.gcd g := Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) common
  have kpos : 0<K := Nat.div_pos (Nat.le_of_dvd pl (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ pl)
  have lpos : 0<L/L.gcd g := Nat.div_pos (Nat.le_of_dvd pl (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ pl)
  have luv : u.lcm v=g*x*y := by rw [←ux,←vy,Nat.lcm_mul_left,cop.lcm_eq_mul,Nat.mul_assoc]
  have lall : L.lcm (u.lcm v)=g*x*y*K := by
    rw [luv,Nat.lcm_eq_mul_div,Nat.mul_comm L (g*x*y),Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
  rw [lall,←ux,←vy] at target
  have canceled : (g*(2*F)+K)*x*y=(g*P)*x*y+(P*(x+y)+h) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    apply Nat.succ.inj
    change _ + 1 = _ + 1
    calc
      _ = 2*F*(g*x)*(g*y)+g*x*y*K+1 := by ring
      _ = P*(g*x+1)*(g*y+1) := target.symm
      _ = _ := by linear_combination pref
  have positive : 0<P*(x+y)+h := by positivity
  have coef : g*P < g*(2*F)+K := by
    by_contra! le
    have ht := Nat.mul_le_mul_right y (Nat.mul_le_mul_right x le)
    omega
  let A := g*(2*F)+K-g*P
  have apos : 0<A := Nat.sub_pos_of_lt coef
  have asum : A+g*P=g*(2*F)+K := Nat.sub_add_cancel coef.le
  have norm : A*x*y=P*(x+y)+h := by
    rw [←asum,Nat.add_mul,Nat.add_mul] at canceled
    omega
  have acop : A.Coprime P := by
    apply Nat.coprime_of_dvd
    intro z prime za zp
    have dv : z∣A*x*y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left za x) y
    rw [norm] at dv
    have zh := (Nat.dvd_add_right (dvd_mul_of_dvd_left zp (x+y))).mp dv
    have one := Nat.dvd_sub zp (dvd_mul_of_dvd_right zh g)
    rw [show P-g*h=1 by omega] at one
    exact prime.not_dvd_one one
  have dy : (A*x-P)*y=P*x+h := by
    rw [Nat.sub_mul,norm,Nat.mul_add P x y]
    rw [Nat.add_right_comm, Nat.add_sub_cancel]
  have rhs : 0<P*x+h := by positivity
  have lo : P<A*x := by
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le,zero_mul] at dy
    omega
  have boundh : h<P := by have := Nat.le_mul_of_pos_left h gp; omega
  have hi : A*x<2*P := by
    by_contra! ge
    have mon := Nat.mul_le_mul (show P≤A*x-P by omega) (show x+1≤y by omega)
    rw [dy,Nat.mul_add,mul_one] at mon
    omega
  have eg : g%2=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd eu ev)
  exact table_excludes pass pm gp gd eg lpos kpos kd rfl apos acop lo hi (ux ▸ sq) sp xy dy cop rfl

private def good (c s : ℕ) : Bool :=
  decide (17≤c ∧ c<s ∧ c.Prime ∧ s.Prime ∧ ¬3∣c-1 ∧ ¬5∣c-1 ∧
    ¬3∣s-1 ∧ ¬5∣s-1 ∧ ¬c∣s-1 ∧ 2*(8*(c-1)*(s-1)^3)<15*c*s^3)

private def checked (z : ℕ × ℕ) : Bool :=
  let (c,s) := z
  search (15*c*s) (8*(c-1)*(s-1)) ((Nat.lcm 4 (c-1)).lcm (s-1)) s

private def rows : List (ℕ × ℕ) := [
  (17,23), (17,29), (23,29), (17,47), (17,53), (17,59),
  (23,53), (23,59), (29,47), (17,83), (17,89), (29,53),
  (17,107), (23,83), (17,113), (23,89), (29,83), (23,107),
  (47,53), (17,149), (29,89), (23,113), (47,59), (17,167),
  (17,173), (17,179), (53,59), (23,137), (17,197), (23,149),
  (17,227), (17,233), (17,257), (17,263), (17,269), (17,293),
  (17,317), (17,347), (17,353), (17,359), (17,383), (17,389),
  (17,419), (17,449), (17,467), (17,479), (17,503), (17,509),
  (17,557), (17,563), (17,569), (17,587), (17,593), (17,599),
  (17,617), (17,653), (17,659), (17,677), (17,683), (17,719),
  (17,743)]


private theorem wheel {s : ℕ} (ps : s.Prime) (lo : 5<s) (n3 : ¬3∣s-1) (n5 : ¬5∣s-1) :
    s%30=17 ∨ s%30=23 ∨ s%30=29 := by
  have nd {p : ℕ} (pp : p.Prime) (lt : p<s) : ¬p∣s := by
    intro d
    rcases (Nat.dvd_prime ps).mp d with h|h
    · exact pp.ne_one h
    · omega
  have d2 := nd (by decide : Nat.Prime 2) (by omega)
  have d3 := nd (by decide : Nat.Prime 3) (by omega)
  have d5 := nd (by decide : Nat.Prime 5) lo
  have table : ∀ i : Fin 30, i.val%2≠0 → i.val%3≠0 → i.val%5≠0 →
      i.val%3≠1 → i.val%5≠1 → i.val=17 ∨ i.val=23 ∨ i.val=29 := by
    intro i; fin_cases i <;> decide
  have t := table ⟨s%30,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2∣30), Nat.mod_mod_of_dvd _ (by decide : 3∣30),
    Nat.mod_mod_of_dvd _ (by decide : 5∣30)] at t
  exact t (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1700000 in
private theorem covers (c s : ℕ) (cb : c<63) (sb : s<768) (ad : good c s=true) :
    (c,s) ∈ rows := by
  let C : List ℕ := [17,23,29,47,53,59]
  let W : List ℕ := [17,23,29]
  have H := ad
  unfold good at H
  obtain ⟨lower,cs,pc,ps,c3,c5,s3,s5,_⟩ := of_decide_eq_true H
  have cw := wheel pc (by omega) c3 c5
  have sc := wheel ps (by omega) s3 s5
  have cm : c ∈ C := by simp only [C,List.mem_cons,List.not_mem_nil,or_false]; omega
  have sm : s%30 ∈ W := by simpa only [W,List.mem_cons,List.not_mem_nil,or_false] using sc
  have table : C.all (fun c => W.all (fun w => (List.range 26).all (fun i =>
      !good c (30*i+w) || decide ((c,30*i+w)∈rows))))=true := by decide +kernel
  have h1 := List.all_eq_true.mp table c cm
  have h2 := List.all_eq_true.mp h1 (s%30) sm
  have h3 := List.all_eq_true.mp h2 (s/30) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod,ad,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h3

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row5865 : checked (17,23) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row7395 : checked (17,29) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row10005 : checked (23,29) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row11985 : checked (17,47) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row13515 : checked (17,53) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row15045 : checked (17,59) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row18285 : checked (23,53) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row20355 : checked (23,59) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row20445 : checked (29,47) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row21165 : checked (17,83) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row22695 : checked (17,89) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row23055 : checked (29,53) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row27285 : checked (17,107) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row28635 : checked (23,83) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row28815 : checked (17,113) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row30705 : checked (23,89) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row36105 : checked (29,83) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row36915 : checked (23,107) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row37365 : checked (47,53) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row37995 : checked (17,149) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row38715 : checked (29,89) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row38985 : checked (23,113) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row41595 : checked (47,59) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row42585 : checked (17,167) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row44115 : checked (17,173) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row45645 : checked (17,179) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row46905 : checked (53,59) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row47265 : checked (23,137) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row50235 : checked (17,197) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row51405 : checked (23,149) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row57885 : checked (17,227) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row59415 : checked (17,233) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row65535 : checked (17,257) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row67065 : checked (17,263) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row68595 : checked (17,269) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row74715 : checked (17,293) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row80835 : checked (17,317) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row88485 : checked (17,347) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row90015 : checked (17,353) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row91545 : checked (17,359) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row97665 : checked (17,383) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row99195 : checked (17,389) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row106845 : checked (17,419) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row114495 : checked (17,449) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row119085 : checked (17,467) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row122145 : checked (17,479) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row128265 : checked (17,503) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row129795 : checked (17,509) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row142035 : checked (17,557) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row143565 : checked (17,563) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row145095 : checked (17,569) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row149685 : checked (17,587) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row151215 : checked (17,593) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row152745 : checked (17,599) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row157335 : checked (17,617) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row166515 : checked (17,653) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row168045 : checked (17,659) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row172635 : checked (17,677) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row174165 : checked (17,683) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row183345 : checked (17,719) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1700000 in
private theorem row189465 : checked (17,743) = true := by decide +kernel

private theorem prefix_checked {c s : ℕ} (cb : c<63) (sb : s<768) (ad : good c s=true) :
    checked (c,s)=true := by
  have every (w : ℕ × ℕ) (mem : w ∈ rows) : checked w=true := by
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row5865
    · exact row7395
    · exact row10005
    · exact row11985
    · exact row13515
    · exact row15045
    · exact row18285
    · exact row20355
    · exact row20445
    · exact row21165
    · exact row22695
    · exact row23055
    · exact row27285
    · exact row28635
    · exact row28815
    · exact row30705
    · exact row36105
    · exact row36915
    · exact row37365
    · exact row37995
    · exact row38715
    · exact row38985
    · exact row41595
    · exact row42585
    · exact row44115
    · exact row45645
    · exact row46905
    · exact row47265
    · exact row50235
    · exact row51405
    · exact row57885
    · exact row59415
    · exact row65535
    · exact row67065
    · exact row68595
    · exact row74715
    · exact row80835
    · exact row88485
    · exact row90015
    · exact row91545
    · exact row97665
    · exact row99195
    · exact row106845
    · exact row114495
    · exact row119085
    · exact row122145
    · exact row128265
    · exact row129795
    · exact row142035
    · exact row143565
    · exact row145095
    · exact row149685
    · exact row151215
    · exact row152745
    · exact row157335
    · exact row166515
    · exact row168045
    · exact row172635
    · exact row174165
    · exact row183345
    · exact row189465
  exact every _ (covers c s cb sb ad)
private theorem scaled {a x : ℕ} (h : a ≤ x) : (a-1)*x ≤ a*(x-1) := by
  rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one,Nat.mul_comm a x]
  omega

private theorem bound_six {a b c s q r A B C S Q R : ℕ}
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hs : S ≤ s) (hq : Q ≤ q) (hr : R ≤ r)
    (hp : 0 < A*B*C*S*Q*R) (bound : A*B*C*S*Q*R ≤ 2*((A-1)*(B-1)*(C-1)*(S-1)*(Q-1)*(R-1))) :
    a*b*c*s*q*r ≤ 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) := by
  have sc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (scaled ha) (scaled hb)) (scaled hc)) (scaled hs)) (scaled hq)) (scaled hr)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (2*((A-1)*(B-1)*(C-1)*(S-1)*(Q-1)*(R-1)))*(a*b*c*s*q*r) := Nat.mul_le_mul_right _ bound
    _ ≤ _ := by linear_combination 2*sc

private theorem shape {a b c s q r : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (ps : s.Prime) (pq : q.Prime) (pr : r.Prime)
    (ab : a<b) (bc : b<c) (cs : c<s) (sq : s<q) (qr : q<r)
    (nab : ¬a∣b-1) (nac : ¬a∣c-1) (nas : ¬a∣s-1) (naq : ¬a∣q-1) (nar : ¬a∣r-1)
    (nbc : ¬b∣c-1) (nbs : ¬b∣s-1) (ncs : ¬c∣s-1)
    (big : 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) < a*b*c*s*q*r) :
    a=3 ∧ b=5 ∧ c<63 ∧ s<768 ∧ good c s=true := by
  have a2 := pa.two_le
  have ane : a≠2 := by rintro rfl; exact nab (pb.even_sub_one (by omega)).two_dvd
  have bound {n m p : ℕ} (hp : p.Prime) (hmp : m<p)
      (table : ∀ y : Fin n, y.val.Prime → m < y.val → False) : n ≤ p := by
    by_contra! lt; exact table ⟨p,lt⟩ hp hmp
  have aa : a=3 := by
    by_contra ne
    have a4 : a≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pa)
    have A : 5 ≤ a := by omega
    have B : 7 ≤ b := bound pb (show 5<b by omega) (by decide)
    have C : 11 ≤ c := bound pc (show 7<c by omega) (by decide)
    have S : 13 ≤ s := bound ps (show 11<s by omega) (by decide)
    have Q : 17 ≤ q := bound pq (show 13<q by omega) (by decide)
    have R : 19 ≤ r := bound pr (show 17<r by omega) (by decide)
    exact big.not_ge (bound_six A B C S Q R (by decide) (by decide))
  subst a
  have bound3 {n m p : ℕ} (hp : p.Prime) (hmp : m<p) (no : ¬3∣p-1)
      (table : ∀ y : Fin n, y.val.Prime → m<y.val → ¬3∣y.val-1 → False) : n ≤ p := by
    by_contra! lt; exact table ⟨p,lt⟩ hp hmp no
  have bb : b=5 := by
    by_contra ne
    have nb4 : b≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ pb)
    have B : 11 ≤ b := bound3 pb (show 5<b by omega) nab (by decide)
    have C : 17 ≤ c := bound3 pc (show 11<c by omega) nac (by decide)
    have S : 23 ≤ s := bound3 ps (show 17<s by omega) nas (by decide)
    have Q : 29 ≤ q := bound3 pq (show 23<q by omega) naq (by decide)
    have R : 41 ≤ r := bound3 pr (show 29<r by omega) nar (by decide)
    exact big.not_ge (bound_six le_rfl B C S Q R (by decide) (by decide))
  subst b
  have c17 : 17 ≤ c := by
    have t : ∀ k : Fin 17, 5<k.val → k.val.Prime → ¬3∣k.val-1 → ¬5∣k.val-1 → False := by decide
    by_contra! lt; exact t ⟨c,lt⟩ bc pc nac nbc
  have cb : c<63 := by
    by_contra! ge
    exact big.not_ge (bound_six le_rfl le_rfl ge (show 63 ≤ s by omega)
      (show 63 ≤ q by omega) (show 63 ≤ r by omega) (by decide) (by decide))
  have sb : s<768 := by
    by_contra! ge
    exact big.not_ge (bound_six le_rfl le_rfl c17 ge
      (show 768 ≤ q by omega) (show 768 ≤ r by omega) (by decide) (by decide))
  have broad : 2*(8*(c-1)*(s-1)^3)<15*c*s^3 := by
    by_contra! h
    apply big.not_ge
    have cpos := pc.pos
    have spos := ps.pos
    apply bound_six le_rfl le_rfl le_rfl le_rfl (show s ≤ q by omega) (show s ≤ r by omega) (by positivity)
    change 15*c*s*s*s ≤ 2*(8*(c-1)*(s-1)*(s-1)*(s-1))
    nlinarith only [h]
  exact ⟨rfl,rfl,cb,sb,decide_eq_true ⟨c17,cs,pc,ps,nac,nbc,nas,nbs,ncs,broad⟩⟩
/-- Six ordered Korselt primes cannot realize quotient two with remainder the exponent. -/
theorem ordered_exclusion {a b c s q r : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (ps : s.Prime) (pq : q.Prime) (pr : r.Prime)
    (ab : a<b) (bc : b<c) (cs : c<s) (sq : s<q) (qr : q<r)
    (korselt : ∀ z ∈ [a,b,c,s,q,r], z-1 ∣ a*b*c*s*q*r-1) :
    a*b*c*s*q*r ≠ 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) +
      ((((a-1).lcm (b-1)).lcm (c-1)).lcm (s-1)).lcm ((q-1).lcm (r-1)) + 1 := by
  intro target
  have nd {x y : ℕ} (hp : x.Prime) (hx : x ∈ [a,b,c,s,q,r]) (hy : y ∈ [a,b,c,s,q,r]) : ¬x∣y-1 := by
    intro bad
    have xd : x∣a*b*c*s*q*r := by simpa [mul_assoc] using (List.dvd_prod hx)
    have both := Nat.dvd_sub xd (bad.trans (korselt y hy))
    have pos : 0<a*b*c*s*q*r := by
      have := pa.pos; have := pb.pos; have := pc.pos; have := ps.pos; have := pq.pos; have := pr.pos; positivity
    rw [show a*b*c*s*q*r-(a*b*c*s*q*r-1)=1 by omega] at both
    exact hp.not_dvd_one both
  have big : 2*((a-1)*(b-1)*(c-1)*(s-1)*(q-1)*(r-1)) < a*b*c*s*q*r := by omega
  obtain ⟨rfl,rfl,cb,sb,ad⟩ := shape pa pb pc ps pq pr ab bc cs sq qr
    (nd pa (by simp) (by simp)) (nd pa (by simp) (by simp)) (nd pa (by simp) (by simp))
    (nd pa (by simp) (by simp)) (nd pa (by simp) (by simp)) (nd pb (by simp) (by simp))
    (nd pb (by simp) (by simp)) (nd pc (by simp) (by simp)) big
  have pass := prefix_checked cb sb ad
  change search (15*c*s) (8*(c-1)*(s-1)) ((Nat.lcm 4 (c-1)).lcm (s-1)) s = true at pass
  have cn := pc.one_lt
  have sn := ps.one_lt
  have qn := pq.one_lt
  have rn := pr.one_lt
  have psize : 1<15*c*s := by nlinarith only [Nat.mul_le_mul cn sn]
  have lpos : 0<((Nat.lcm 4 (c-1)).lcm (s-1)) :=
    Nat.lcm_pos (Nat.lcm_pos (by decide) (Nat.sub_pos_of_lt cn)) (Nat.sub_pos_of_lt sn)
  apply no_extension (u:=q-1) (v:=r-1) pass psize lpos ps.pos (Nat.sub_pos_of_lt qn)
    (by omega) (by omega) (pq.even_sub_one (by omega)).two_dvd (pr.even_sub_one (by omega)).two_dvd
  · rw [Nat.sub_add_cancel pq.pos,Nat.sub_add_cancel pr.pos]
    exact korselt q (by simp)
  · rw [Nat.sub_add_cancel pq.pos,Nat.sub_add_cancel pr.pos]
    change 15*c*s*q*r = 2*(8*(c-1)*(s-1)*(q-1)*(r-1)) +
      ((Nat.lcm 4 (c-1)).lcm (s-1)).lcm ((q-1).lcm (r-1))+1 at target
    simpa only [mul_assoc] using target

end SixCarmichael

theorem OMA.solution : OMA.R_oeis_a290281_R1_H1_R1_H1_R1.H3 :=
  @SixCarmichael.ordered_exclusion
