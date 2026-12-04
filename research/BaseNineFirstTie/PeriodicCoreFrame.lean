import RegularCycleCore

/-! Extract the canonical inner multiset at every member of a regular ordinary cycle. -/
namespace PeriodicCoreFrame
open KaprekarDigits LiftCore LiftBags LiftFamily OddFixedFrame OddFixedConsequences RegularCycleCore

def core (B n : ℕ) : Bag :=
  let s := (hist B n).count 0
  hist B n-(s • {0}+s • {(B:ℤ)})

theorem identifies {B n s : ℕ} {x : Bag} (form : hist B n=outer B s x) (zeros : (hist B n).count 0=s) :
    core B n=x := by
  rw [core,zeros,form,outer]
  rw [show s • {(0:ℤ)}+x+s • {(B:ℤ)}=x+(s • {(0:ℤ)}+s • {(B:ℤ)}) by ac_rfl]
  exact add_tsub_cancel_right x _

theorem at_iterate {B n : ℕ} (cycle : RegularCycle B n) (j : ℕ) : RegularCycle B ((step (B+1))^[j] n) := by
  obtain ⟨⟨k,pos,ret⟩,all⟩ := cycle
  refine ⟨⟨k,pos,ret.apply_iterate j⟩,?_⟩
  intro i
  rw [←Function.iterate_add_apply]
  exact all _

theorem form {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) :
    ready B (core B n) ∧ hist B n=outer B ((hist B n).count 0) (core B n) ∧
      (∀ j : ℕ, 0<j → j≤B → 0<(core B n).count (j:ℤ)) ∧
      core B (step (B+1) n)=advance B (core B n) := by
  obtain ⟨x,rd,frame,next,full⟩ := successor_core hb cycle
  have now := identifies frame rfl
  rw [now]
  exact ⟨rd,frame,full,identifies next (zero_constant hb cycle).symm⟩

theorem orbit {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) (j : ℕ) :
    core B ((step (B+1))^[j] n)=(advance (B:ℤ))^[j] (core B n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',(form hb (at_iterate cycle j)).2.2.2,ih]

theorem periodic {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) :
    ∃ k : ℕ, 0<k ∧ Function.IsPeriodicPt (advance B) k (core B n) := by
  obtain ⟨k,pos,ret⟩ := cycle.1
  refine ⟨k,pos,?_⟩
  change (advance (B:ℤ))^[k] (core B n)=_
  rw [←orbit hb cycle,ret.eq]

theorem previous {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) :
    ∃ y : Bag, ready B y ∧ advance B y=core B n := by
  obtain ⟨k,pos,ret⟩ := cycle.1
  let m := (step (B+1))^[k-1] n
  have last : step (B+1) m=n := by
    change step (B+1) ((step (B+1))^[k-1] n)=n
    rw [←Function.iterate_succ_apply' (step (B+1)) (k-1) n,show (k-1).succ=k by omega]
    exact ret
  have info := form hb (at_iterate cycle (k-1))
  exact ⟨core B m,info.1,info.2.2.2.symm.trans (congrArg _ last)⟩

theorem symmetry {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) : symmetric B (core B n) := by
  obtain ⟨y,_,eq⟩ := previous hb cycle
  rw [←eq]
  exact advance_sym B y

theorem width {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) :
    (Nat.digits (B+1) n).length=2*(hist B n).count 0+(core B n).card := by
  have eq := congrArg Multiset.card (form hb cycle).2.1
  simpa [hist,outer,KaprekarNatural.digits,two_mul,add_assoc,add_comm,add_left_comm] using eq

end PeriodicCoreFrame
