import FixedCounter
import FixedSubgroup

/-! Counterexamples in all odd bases whose largest digit has a nontrivial odd divisor. -/
namespace FixedResults
open LiftCore LiftBags LiftFamily LiftOrbit LiftRegular FixedTransport FixedSubgroup KaprekarDigits

def candidate (a t c : ℕ) := numeral (a*t) (full (a*t)+extras a t c)

private theorem construction {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (even : Even a) (odd : Odd t) (c : ℕ) :
    ready (a*t:ℕ) (full (a*t)+extras a t c) ∧
      advance (a*t:ℕ) (full (a*t)+extras a t c)=full (a*t)+extras a t c := by
  have ⟨neg,mult⟩ := invariants ha ht odd
  have ev : (a*t)%2=0 := Nat.even_iff.mp (even.mul_right t)
  have pos := Nat.mul_pos ha ht
  exact trades (by omega) ev c neg mult (located ha ht c) (exchange ha ht c)

/-- The selected nonzero multiples occur 1+c times; the remaining positive digits occur twice. -/
theorem family {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (even : Even a) (odd : Odd t) (c : ℕ) :
    let b := a*t+1
    let n := candidate a t c
    step b n=n ∧ primitiveProper b n ∧ (Nat.digits b n).length=2*(a*t)+1-(t-1)+c*(t-1) ∧
      bag (KaprekarNatural.digits b n)={0}+(full (a*t)+extras a t c)+{((a*t:ℕ):ℤ)} := by
  obtain ⟨safe,fix⟩ := construction ha ht even odd c
  obtain ⟨kn,proper,width,profile⟩ := realization (Nat.mul_pos ha ht) (located ha ht c) safe fix
  refine ⟨kn,proper,?_,profile⟩
  change (Nat.digits (a*t+1) (numeral (a*t) _)).length=_
  rw [width]
  have card := congrArg Multiset.card (exchange ha ht c)
  simp only [Multiset.card_add,Multiset.card_nsmul,multiples_card,Multiset.coe_card,lower,labels_length] at card
  have size := Nat.le_mul_of_pos_left t ha
  omega

theorem infinitely_many {a t : ℕ} (ha : 0 < a) (ht : 1 < t) (even : Even a) (odd : Odd t) :
    Set.Infinite {n | step (a*t+1) n=n ∧ primitiveProper (a*t+1) n} := by
  apply Set.infinite_of_injective_forall_mem (f:=candidate a t)
  · intro c d eq
    have h := congrArg (fun n => (Nat.digits (a*t+1) n).length) eq
    rw [(family ha (by omega) even odd c).2.2.1,(family ha (by omega) even odd d).2.2.1] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<t-1) (Nat.add_left_cancel h)
  · intro c
    have h := family ha (by omega) even odd c
    exact ⟨h.1,h.2.1⟩

private theorem split_count (w : Bag) (i : ℤ) :
    w.countP (fun d => d ≤ i)=w.countP (fun d => d < i)+w.count i := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons d w ih =>
    simp only [Multiset.countP_cons,Multiset.count_cons,ih]
    split_ifs <;> omega

private theorem singleton_count (p : ℤ → Prop) [DecidablePred p] (z : ℤ) :
    ({z} : Bag).countP p = if p z then 1 else 0 := by
  change (z ::ₘ (0:Bag)).countP p=_
  rw [Multiset.countP_cons,Multiset.countP_zero,zero_add]

private theorem left_count (b n i : ℕ) :
    (bag (KaprekarNatural.digits b n)).countP (fun d : ℤ => d ≤ (i:ℤ)) =
      (Nat.digits b n).countP (fun d => decide (d ≤ i)) := by
  simp [KaprekarNatural.digits,List.countP_map,Function.comp_def]

private theorem right_count (b n j : ℕ) :
    (bag (KaprekarNatural.digits b n)).countP (fun d => (j:ℤ)≤d) =
      (Nat.digits b n).countP (fun d => decide (j≤d)) := by
  simp [KaprekarNatural.digits,List.countP_map,Function.comp_def]

/-- With a single copy of the interior digit i, reflection forces equality at i and B+1-i. -/
theorem collision {B n i : ℕ} (hi : 0 < i) (half : 2*i≤B) {w : Bag}
    (profile : bag (KaprekarNatural.digits (B+1) n)={0}+w+{(B:ℤ)}+{(B:ℤ)})
    (mirror : w.map (fun j => (B:ℤ)-j)=w) (one : w.count (i:ℤ)=1) :
    ¬ FixedCounter.inequality (B+1) n := by
  let j := B+1-i
  have hiB : (i:ℤ)<B := by omega
  have ji : (j:ℤ)=(B:ℤ)+1-i := by dsimp [j]; omega
  have reflected : w.countP (fun d => (j:ℤ)≤d)=w.countP (fun d => d<(i:ℤ)) := by
    conv_lhs => rw [← mirror]
    rw [Multiset.countP_map,← Multiset.countP_eq_card_filter]
    apply Multiset.countP_congr rfl
    intro d _
    apply propext
    omega
  have eq : (Nat.digits (B+1) n).countP (fun d => decide (d ≤ i)) =
      (Nat.digits (B+1) n).countP (fun d => decide (j ≤ d)) := by
    rw [← left_count,← right_count,profile]
    simp only [Multiset.countP_add,singleton_count]
    rw [reflected,split_count,one]
    split_ifs <;> omega
  intro h
  exact h ⟨i,by omega⟩ ⟨j,by dsimp [j]; omega⟩ (by change i<j; dsimp [j]; omega) eq

/-- Removing one occurrence of each selected digit violates the inequality conjecture. -/
theorem short {a t : ℕ} (ha : 0 < a) (ht : 2 < t) (even : Even a) (odd : Odd t) :
    let b := a*t+1
    let n := candidate a t 0
    step b n=n ∧ primitiveProper b n ∧ ¬ FixedCounter.inequality b n ∧
      (Nat.digits b n).length=2*(a*t)+1-(t-1) ∧ (Nat.digits b n).length < 2*b-1 := by
  let B := a*t
  let s := multiples a t
  let e := extras a t 0
  let w := FixedTransport.interior B+e
  have bp : 0 < B := Nat.mul_pos ha (by omega)
  have half : 2*a≤B := by dsimp [B]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left a (by omega : 2≤t)
  have lt : a<B := by omega
  obtain ⟨kn,pp,wid,prof⟩ := family ha (by omega) even odd 0
  simp only [zero_mul,add_zero] at wid
  have fullEq : full B=FixedTransport.interior B+{(B:ℤ)} := by rw [full,lower_end bp,bag_append]; rfl
  have frame : bag (KaprekarNatural.digits (B+1) (candidate a t 0))={0}+w+{(B:ℤ)}+{(B:ℤ)} := by
    change _ = {0}+(FixedTransport.interior B+e)+_+_
    change _ = {0}+(full B+e)+{(B:ℤ)} at prof
    rw [prof,fullEq]; ac_rfl
  have eqCore : full B+e=w+{(B:ℤ)} := by rw [fullEq]; dsimp only [w]; ac_rfl
  have fix := (construction ha (by omega) even odd 0).2
  change advance B (full B+e)=full B+e at fix
  have symm := advance_sym B (full B+e)
  rw [fix,eqCore,symmetric,Multiset.map_add,Multiset.map_singleton,neg_top bp] at symm
  have mirror : w.map (fun d => (B:ℤ)-d)=w := by
    refine (Multiset.map_congr rfl (fun d hd => ?_)).trans (add_right_cancel symm)
    apply Eq.symm ∘ rep_neg
    rcases Multiset.mem_add.mp hd with mem|mem
    · exact (lower_mem bp d).mp mem
    · exact located ha (by omega) 0 d mem
  have nd : (FixedTransport.interior B).Nodup := Multiset.coe_nodup.mpr ((labels_order 1 (B-1)).imp (fun h => ne_of_lt h))
  have ca : (FixedTransport.interior B).count (a:ℤ)=1 := Multiset.count_eq_one_of_mem nd ((lower_mem bp _).mpr (by omega))
  have mem : (a:ℤ)∈s := (multiples_mem (by omega : 0<t) _).mpr ⟨1,by omega,by simp⟩
  have pos := Multiset.count_pos.mpr mem
  have exchange0 : e+s=FixedTransport.interior B := by simpa [e,s,B] using exchange ha (by omega : 0<t) 0
  have z := congrArg (Multiset.count (a:ℤ)) exchange0
  rw [Multiset.count_add,ca] at z
  have one : w.count (a:ℤ)=1 := by change (FixedTransport.interior B+e).count _=_; rw [Multiset.count_add,ca]; omega
  exact ⟨kn,pp,collision ha half frame mirror one,wid,by rw [wid]; omega⟩

/-- In base 12r+1 the family covers every odd width starting at 24r-1. -/
theorem widths_twelve {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ n : ℕ, step (12*r+1) n=n ∧ primitiveProper (12*r+1) n ∧
      (Nat.digits (12*r+1) n).length=24*r-1+2*c := by
  have h := family (a:=4*r) (t:=3) (by omega) (by decide) ⟨2*r,by omega⟩ (by decide) c
  refine ⟨candidate (4*r) 3 c,?_⟩
  rw [show 12*r=4*r*3 by ring]
  exact ⟨h.1,h.2.1,by rw [h.2.2.1]; omega⟩

/-- Both proposed generalizations fail in every base congruent to one modulo twelve. -/
theorem refutes {r : ℕ} (hr : 0 < r) :
    let b := 12*r+1
    b%4=1 ∧ ∃ x y : ℕ, x≠y ∧ step b x=x ∧ step b y=y ∧
      primitiveProper b x ∧ primitiveProper b y ∧ ¬ FixedCounter.inequality b x ∧
      (Nat.digits b x).length=2*b-3 ∧ (Nat.digits b y).length=2*b-1 := by
  have shortPt := short (a:=4*r) (t:=3) (by omega) (by decide) ⟨2*r,by omega⟩ (by decide)
  obtain ⟨y,ky,py,wy⟩ := widths_twelve hr 1
  let x := candidate (4*r) 3 0
  have lin : 4*r*3=12*r := by ring
  have hx : step (12*r+1) x=x ∧ primitiveProper (12*r+1) x ∧
      ¬ FixedCounter.inequality (12*r+1) x ∧ (Nat.digits (12*r+1) x).length=24*r-1 := by
    dsimp only at shortPt
    rw [lin] at shortPt
    exact ⟨shortPt.1,shortPt.2.1,shortPt.2.2.1,by rw [show x=candidate (4*r) 3 0 from rfl,shortPt.2.2.2.1]; omega⟩
  have ne : x≠y := by
    intro eq
    have width := hx.2.2.2
    rw [eq,wy] at width
    omega
  exact ⟨by omega,x,y,ne,hx.1,ky,hx.2.1,py,hx.2.2.1,by rw [hx.2.2.2]; omega,by rw [wy]; omega⟩

end FixedResults
