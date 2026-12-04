import KaprekarImageCodes

/-! Antisymmetric digit statistics recover the two endpoint labels off the diagonal. -/
namespace KaprekarImageSignature
open KaprekarHistograms KaprekarImageGaps KaprekarImageCodes

def test (b : ℕ) (f : ℕ → ℤ) : Hist b →+ ℤ where
  toFun h := ∑ i : Fin b, (h i:ℤ)*f i
  map_zero' := by simp
  map_add' h q := by simp [add_mul,Finset.sum_add_distrib]

theorem test_u {b j : ℕ} (hj : j<b) (f : ℕ → ℤ) : test b f (u b j)=f j := by
  let i : Fin b := ⟨j,hj⟩
  have eq (v : Fin b) : (j:ℤ)=digit v ↔ v=i := by simp [digit,i,Fin.ext_iff,eq_comm]
  simp [test,u,unit,eq,ite_mul,i]

private def band (b : ℕ) (f : ℕ → ℤ) (j : ℕ) := if j<half b then f j else 0
private def anti (b : ℕ) (f : ℕ → ℤ) (j : ℕ) := band b f j-band b f (top b-j)
private def delta (b : ℕ) (f : ℕ → ℤ) (j : ℕ) := anti b f j-anti b f (j-1)
private def coeff (b : ℕ) : ℤ := if b=2*half b then 2 else 1
private def mult (b : ℕ) : ℤ := 1+coeff b*((half b:ℤ)-1)
def flag (j t : ℕ) : ℤ := if j=t then 1 else 0
def signature (t : ℕ) : Code → ℤ
  | .many a d _ => flag a t-flag d t
  | _ => 0

private theorem anti_rev {b j : ℕ} (hj : j≤top b) (f : ℕ → ℤ) :
    anti b f (top b-j) = -anti b f j := by
  simp only [anti,show top b-(top b-j)=j by omega]; omega

private theorem anti_low {b j : ℕ} (hj : j<half b) (f : ℕ → ℤ) : anti b f j=f j := by
  have no : ¬top b-j<half b := by unfold top half at *; omega
  simp [anti,band,hj,no]

private theorem anti_top {b : ℕ} (hb : 2≤b) {f : ℕ → ℤ} (z : f 0=0) : anti b f (top b)=0 := by
  have h := anti_rev (b:=b) (j:=0) (Nat.zero_le _) f
  simpa [anti_low (show 0<half b by unfold half; omega),z] using h

private theorem delta_low {b j : ℕ} (p : 1≤j) (h : j<half b) (f : ℕ → ℤ) :
    delta b f j=f j-f (j-1) := by
  rw [delta,anti_low h,anti_low (by omega)]

private theorem delta_last {b : ℕ} (hb : 2≤b) (f : ℕ → ℤ) :
    delta b f (half b)= -coeff b*f (half b-1) := by
  have below : half b-1<half b := by unfold half; omega
  rw [delta,anti_low below]
  by_cases even : b=2*half b
  · have eq : top b-half b=half b-1 := by unfold top half at *; omega
    simp only [anti,band,lt_irrefl,if_false,eq,if_pos below,coeff,if_pos even]; ring
  · have eq : top b-half b=half b := by unfold top half at *; omega
    simp [anti,band,coeff,even,eq]

private theorem neutral_pair {b j : ℕ} (hb : 2≤b) (hj : j≤top b) (f : ℕ → ℤ) :
    test b (anti b f) (pair b j)=0 := by
  have t : top b<b := by unfold top; omega
  simp only [pair,map_add,test_u (hj.trans_lt t),test_u (show top b-j<b by omega),anti_rev hj,add_neg_cancel]

private theorem neutral_mass {b : ℕ} (hb : 2≤b) (f : ℕ → ℤ) (ps : Multiset ℕ)
    (bound : ∀ j∈ps, j≤top b) : test b (anti b f) (mass b ps)=0 := by
  induction ps using Multiset.induction_on with
  | empty => simp [mass]
  | cons j ps ih =>
    have h := neutral_pair hb (bound j (by simp)) f
    have t := ih (fun k hk => bound k (by simp [hk]))
    simpa [mass,h] using (show test b (anti b f) (pair b j)+test b (anti b f) (mass b ps)=0 by rw [h,t,add_zero])

private theorem marks_test {b a d : ℕ} (hb : 2≤b) (a1 : 1≤a) (ah : a≤half b)
    (d1 : 1≤d) (dh : d≤half b) (f : ℕ → ℤ) :
    test b (anti b f) (marks b (b-a) d)=delta b f a-delta b f d := by
  have atp : a≤top b := by unfold half top at *; omega
  have dtp : d≤top b := by unfold half top at *; omega
  have topb : top b<b := by unfold top; omega
  have outer : b-a = top b-(a-1) := by unfold top; omega
  unfold marks
  rw [show b-(b-a)=a by omega]
  simp only [map_add,test_u (atp.trans_lt topb),test_u (show top b-d<b by omega),
    test_u (show d-1<b by omega),test_u (show b-a<b by omega)]
  rw [outer,anti_rev dtp,anti_rev (show a-1≤top b by omega)]
  unfold delta; ring

private def response (b : ℕ) (f : ℕ → ℤ) : Code → ℤ
  | .many a d _ => delta b f a - delta b f d
  | _ => 0

private theorem measured {b w : ℕ} (hb : 2≤b) (pad : Bool) (f : ℕ → ℤ) (zero : f 0=0)
    {c : Code} (ok : admissible b w c) : test b (anti b f) (value b pad w c)=response b f c := by
  have ht : top b<b := by unfold top; omega
  have topzero := (test_u ht (anti b f)).trans (anti_top hb zero)
  cases c with
  | flat =>
    have h := (test_u (Nat.zero_lt_of_lt hb) (anti b f)).trans
      ((anti_low (show 0<half b by unfold half; omega) f).trans zero)
    cases pad <;> simp only [value,flatValue,Bool.false_eq_true,if_false,if_true,map_nsmul,h,nsmul_zero,map_zero,response]
  | one j =>
    have jr := ok.2
    have jt : j≤top b := by unfold rank top at *; omega
    have eq : test b (anti b f) (solo b pad j)=0 := by
      unfold solo; split
      · exact topzero
      · exact neutral_pair hb jt f
    simp only [value,map_add,map_nsmul,eq,topzero,nsmul_zero,add_zero,response]
  | many a d ps =>
    obtain ⟨a1,ah,d1,dh,range,_⟩ := ok
    have mid := neutral_mass hb f ps (fun j hj => by have h := (range j hj).2; unfold rank top at *; omega)
    simp only [value,map_add,map_nsmul,marks_test hb a1 ah d1 dh,mid,topzero,nsmul_zero,add_zero,response]

private theorem ramp_delta {b a : ℕ} (hb : 2≤b) (p : 1≤a) (h : a≤half b) :
    delta b (fun j => (j:ℤ)) a=1-mult b*flag a (half b) := by
  by_cases eq : a=half b
  · subst a; rw [delta_last hb]
    have cast : (half b-1:ℕ)=(half b:ℤ)-1 := by unfold half; omega
    simp [flag,mult,cast]
  · rw [delta_low p (by omega)]
    simp [flag,eq]; omega

private theorem step_delta {b a t : ℕ} (hb : 2≤b) (p : 1≤a) (h : a≤half b) (tp : 1≤t) (ts : t<half b) :
    delta b (fun j => if t≤j then (1:ℤ) else 0) a = flag a t-coeff b*flag a (half b) := by
  by_cases eq : a=half b
  · subst a; rw [delta_last hb]; simp [flag,show half b≠t by omega,show t≤half b-1 by omega]
  · rw [delta_low p (by omega)]
    simp only [flag,eq,if_false,mul_zero,sub_zero]
    split_ifs <;> omega

theorem signature_eq {b w : ℕ} (hb : 2≤b) (pad : Bool) {x y : Code}
    (vx : admissible b w x) (vy : admissible b w y) (eq : value b pad w x=value b pad w y)
    (t : ℕ) (t1 : 1≤t) (ts : t≤half b) : signature t x=signature t y := by
  have equivalent (f : ℕ → ℤ) (z : f 0=0) : response b f x=response b f y := by
    rw [← measured hb pad f z vx,← measured hb pad f z vy,eq]
  have ramp {c : Code} (ok : admissible b w c) :
      response b (fun j => (j:ℤ)) c = -mult b * signature (half b) c := by
    cases c with
    | flat | one => simp [response,signature]
    | many a d ps =>
      obtain ⟨a1,ah,d1,dh,_⟩ := ok
      simp only [response,signature,ramp_delta hb a1 ah,ramp_delta hb d1 dh]; ring
  have neq : -mult b ≠ 0 := by
    have pos : 1≤half b := by unfold half; omega
    unfold mult coeff; split <;> omega
  have atLast := equivalent (fun j => (j:ℤ)) rfl
  rw [ramp vx,ramp vy] at atLast
  have hi := mul_left_cancel₀ neq atLast
  by_cases last : t=half b
  · exact last ▸ hi
  have small : t<half b := by omega
  let f (j : ℕ) : ℤ := if t≤j then 1 else 0
  have step {c : Code} (ok : admissible b w c) :
      response b f c = signature t c-coeff b*signature (half b) c := by
    cases c with
    | flat | one => simp [response,signature]
    | many a d ps =>
      obtain ⟨a1,ah,d1,dh,_⟩ := ok
      simp only [response,signature,f,step_delta hb a1 ah t1 small,step_delta hb d1 dh t1 small]; ring
  have same := equivalent f (by simp [f,show ¬t≤0 by omega])
  rw [step vx,step vy,hi] at same
  omega

end KaprekarImageSignature
