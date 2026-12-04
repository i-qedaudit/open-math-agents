import OddFixedMass
import OddFixedBands

/-! Free multiplicities lie on the nonzero odd-order subgroup of the residue group. -/
namespace OddFixedDecompose
open LiftCore LiftBags LiftFamily FixedTransport FixedSubgroup OddFixedMass

def outside (a t c : ℕ) : Bag := c • (FixedTransport.interior (a*t)-multiples a t)
def allowed (a t : ℕ) (q : Bag) := (∀ j∈q, j∈multiples a t) ∧
  symmetric (a*t) q ∧ q.map (move (a*t))=q

theorem split_standard {a t : ℕ} (ha : 0<a) (ht : 0<t) (c : ℕ) :
    outside a t c+c • multiples a t=c • FixedTransport.interior (a*t) := by
  rw [outside,← smul_add,tsub_add_cancel_of_le (multiples_le ha ht)]

theorem outside_sym {a t : ℕ} (ha : 0<a) (ht : 0<t) (odd : Odd t) (c : ℕ) :
    symmetric (a*t) (outside a t c) := by
  have split := split_standard ha ht c
  have eq := congrArg (Multiset.map (negDigit (a*t))) split
  simp only [Multiset.map_add,Multiset.map_nsmul,
    show (multiples a t).map (negDigit (a*t))=_ from (invariants ha ht odd).1,
    show (FixedTransport.interior (a*t)).map (negDigit (a*t))=_ from interior_sym (Nat.mul_pos ha ht)] at eq
  exact add_right_cancel (eq.trans split.symm)

theorem located {a t c : ℕ} (ha : 0<a) (ht : 0<t) {q : Bag} (ok : allowed a t q) :
    inside (a*t) (outside a t c+q) := by
  intro d hd
  apply (lower_mem (Nat.mul_pos ha ht) d).mp
  rcases Multiset.mem_add.mp hd with h|h
  · exact Multiset.mem_of_le (Multiset.sub_le_self ..) (Multiset.mem_nsmul.mp h).2
  · exact Multiset.mem_of_le (multiples_le ha ht) (ok.1 _ h)

theorem recovered {v t c : ℕ} (ht : 0<t) (odd : Odd t) {e : Bag}
    (loc : inside (2^v*t) e) (symm : symmetric (2^v*t) e)
    (stationary : balanced (move (2^v*t)) e (c • FixedTransport.interior (2^v*t))) :
    ∃ q : Bag, allowed (2^v) t q ∧ e=outside (2^v) t c+q := by
  let a : ℕ := 2^v
  let B := a*t
  let h := multiples a t
  let standard := c • FixedTransport.interior B
  let out := outside a t c
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<B := Nat.mul_pos ha ht
  have stdLoc : inside B standard := fun d hd => (lower_mem hb d).mp (Multiset.mem_nsmul.mp hd).2
  have posLoc : inside B (e-standard) := fun d hd => loc d (Multiset.mem_of_le (Multiset.sub_le_self ..) hd)
  have negLoc : inside B (standard-e) := fun d hd => stdLoc d (Multiset.mem_of_le (Multiset.sub_le_self ..) hd)
  have ps := support (v:=v) ht posLoc (surplus stationary)
  have ns := support (v:=v) ht negLoc (deficit stationary)
  have off {d : ℤ} (miss : d∉h) : e.count d=standard.count d := by
    have p := Multiset.count_eq_zero_of_notMem (fun m => miss (ps d m))
    have n := Multiset.count_eq_zero_of_notMem (fun m => miss (ns d m))
    simp only [Multiset.count_sub] at p n
    omega
  have split : out+c • h=standard := split_standard ha ht c
  have out_zero {j : ℤ} (jH : j∈h) : out.count j=0 := by
    have fullOne := Multiset.count_eq_one_of_mem
      (Multiset.coe_nodup.mpr ((labels_order 1 (B-1)).imp ne_of_lt)) (Multiset.mem_of_le (multiples_le ha ht) jH)
    have hPos := Multiset.count_pos.mpr jH
    change (c • (FixedTransport.interior B-h)).count j=0
    rw [Multiset.count_nsmul,Multiset.count_sub]
    change (FixedTransport.interior B).count j=1 at fullOne
    rw [show (FixedTransport.interior B).count j-h.count j=0 by omega,Nat.mul_zero]
  have out_full {j : ℤ} (miss : j∉h) : out.count j=standard.count j := by
    have count := congrArg (Multiset.count j) split
    simpa [Multiset.count_nsmul,Multiset.count_eq_zero_of_notMem miss] using count
  have le : out ≤ e := by
    apply Multiset.le_iff_count.mpr
    intro d
    by_cases hd : d∈h
    · rw [out_zero hd]; omega
    · rw [out_full hd,off hd]
  let q := e-out
  have eq : out+q=e := add_tsub_cancel_of_le le
  have negOut := outside_sym ha ht odd c
  have nq : symmetric B q := by
    change (out.map (negDigit B))=out at negOut
    change e.map (negDigit B)=e at symm
    rw [←eq,Multiset.map_add,negOut] at symm
    exact add_left_cancel symm
  have mq : q.map (move B)=q := by
    change balanced (move B) e standard at stationary
    rw [←eq,←split,signed_parts] at stationary
    have stable := (invariants ha ht odd).2
    change q.map (move B)+c • h=q+(c • h).map (move B) at stationary
    rw [Multiset.map_nsmul,show h.map (move B)=h from stable] at stationary
    exact add_right_cancel stationary
  refine ⟨q,⟨?_,nq,mq⟩,eq.symm⟩
  intro d hd
  by_contra miss
  have pos := Multiset.count_pos.mpr hd
  change 0 < (e-out).count d at pos
  rw [Multiset.count_sub,off miss,out_full miss,Nat.sub_self] at pos
  omega

theorem affine_iff {B c : ℕ} (hb : 2 ≤ B) (ev : B%2=0) (hc : 0<c) {e : Bag}
    (loc : inside B e) (symm : symmetric B e) :
    advance B (c • full B+e)=c • full B+e ↔ balanced (move B) e (c • FixedTransport.interior B) := by
  rw [(OddFixedBands.transition hb ev hc loc symm).2]
  have compare := congrArg (fun b : Bag => c • b) (balance (B:=B) (by omega))
  simp only [smul_add] at compare
  unfold balanced
  rw [Multiset.map_nsmul]
  constructor <;> intro h <;> apply Multiset.ext.mpr <;> intro d <;>
    have base := congrArg (Multiset.count d) compare <;> have input := congrArg (Multiset.count d) h <;>
    simp only [Multiset.count_add] at base input ⊢ <;> omega

theorem core_iff {v t c : ℕ} (ht : 0<t) (odd : Odd t) (hc : 0<c) {e : Bag}
    (loc : inside (2^(v+1)*t) e) :
    let a := 2^(v+1)
    let B := a*t
    advance B (c • full B+e)=c • full B+e ↔ ∃ q : Bag, allowed a t q ∧ e=outside a t c+q := by
  let a := 2^(v+1)
  let B := a*t
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 2 ≤ B := by
    have ge : 2 ≤ a := by dsimp [a]; exact_mod_cast LiftDyadic.power_ge v
    exact le_trans ge (Nat.le_mul_of_pos_right _ ht)
  have ev : B%2=0 := by simp [B,a,pow_succ,Nat.mul_mod]
  have split := split_standard ha ht c
  change advance B (c • full B+e)=c • full B+e ↔ ∃ q, allowed a t q ∧ e=outside a t c+q
  have stable : (full B).map (negDigit B)=full B := by
    have decomp : full B=FixedTransport.interior B+{(B:ℤ)} := by rw [full,lower_end (by omega),bag_append]; rfl
    rw [decomp,Multiset.map_add,Multiset.map_singleton,neg_top (by omega),show (FixedTransport.interior B).map (negDigit B)=_ from interior_sym (by omega)]
  constructor
  · intro fix
    have symm := advance_sym B (c • full B+e)
    change symmetric B (advance B (c • full B+e)) at symm
    rw [fix,symmetric,Multiset.map_add,Multiset.map_nsmul,stable] at symm
    have neg : symmetric B e := add_left_cancel symm
    exact recovered ht odd loc neg ((affine_iff hb ev hc loc neg).mp fix)
  · rintro ⟨q,valid,rfl⟩
    have neg : symmetric B (outside a t c+q) := by
      simp only [symmetric,Multiset.map_add,show (outside a t c).map (negDigit B)=_ from outside_sym ha ht odd c,
        show q.map (negDigit B)=_ from valid.2.1]
    apply (affine_iff hb ev hc loc neg).mpr
    rw [←split,signed_parts]
    unfold balanced
    rw [valid.2.2,Multiset.map_nsmul,(invariants ha ht odd).2]

end OddFixedDecompose
