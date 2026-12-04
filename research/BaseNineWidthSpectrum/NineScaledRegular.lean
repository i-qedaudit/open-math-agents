import NineHomogeneousCore

/-! Ordinary integer realizations of dilated base-nine core cycles with any positive outer count. -/
namespace NineScaledRegular
open KaprekarDigits NineWidthCore NineCatalogueEdges NineHomogeneousCore NineArithmeticStep
open OddFixedFrame RegularCycleCore PeriodicCoreFrame LiteralOrbitCertificate

def value (q s : ℕ) (l : List Row) (i : Fin l.length) :=
  number 8 s (decode (dilate q (l.get (prevIndex i))))

private theorem inject_dilate {q : ℕ} (hq : 0<q) : Function.Injective (dilate q) := by
  rintro ⟨a,b,c,d,t⟩ ⟨a',b',c',d',t'⟩ h
  simpa [dilate,Nat.mul_right_inj hq.ne'] using h

theorem frame {q s : ℕ} (hq : 0<q) (hs : 0<s) {l : List Row} (valid : correct l) (i : Fin l.length) :
    hist 8 (value q s l i)=outer 8 s (decode (dilate q (l.get i))) := by
  let j := prevIndex i
  have e : edge (dilate q (l.get j))=some (dilate q (l.get i)) := by
    rw [edge_dilate hq,(valid.2 j).2]
    simp [j,succ_prev]
  obtain ⟨rd,next⟩ := advances e
  have out := (FramedPeriodicNumber.output (by decide) hs rd).2
  change hist 8 (value q s l i)=outer 8 s (LiftBags.advance 8 (decode (dilate q (l.get j)))) at out
  rwa [next] at out

theorem step_value {q s : ℕ} (hq : 0<q) (hs : 0<s) {l : List Row} (valid : correct l) (i : Fin l.length) :
    step 9 (value q s l i)=value q s l (succIndex i) := by
  have e : edge (dilate q (l.get i))=some (dilate q (l.get (succIndex i))) := by
    rw [edge_dilate hq,(valid.2 i).2]
    rfl
  change _=number 8 s (decode (dilate q (l.get (prevIndex (succIndex i)))))
  rw [prev_succ]
  exact FramedPeriodicNumber.step_from (by decide) hs (advances e).1 (frame hq hs valid i)

theorem realizes {q s : ℕ} (hq : 0<q) (hs : 0<s) {l : List Row} (valid : correct l) (i : Fin l.length) :
    RegularCycle 8 (value q s l i) ∧ Function.minimalPeriod (step 9) (value q s l i)=l.length := by
  let v := value q s l
  have hk : 0<l.length := Nat.zero_lt_of_lt i.isLt
  have table (j : Fin l.length) : step 9 (v j)=v (residue hk (j.val+1)) := by
    rw [←succ_residue hk j]
    exact step_value hq hs valid j
  have inj : Function.Injective v := by
    intro a b eq
    have eqf := congrArg (hist 8) eq
    change hist 8 (value q s l a)=hist 8 (value q s l b) at eqf
    rw [frame hq hs valid a,frame hq hs valid b] at eqf
    simp only [outer,add_left_inj,add_right_inj] at eqf
    exact valid.1.injective_get (inject_dilate hq (by simpa only [read_decode] using congrArg read eqf))
  let base := v (residue hk 0)
  have least : Function.minimalPeriod (step 9) base=l.length := by
    apply least_table hk _ v table
    intro j ne eq
    exact ne (by simpa only [residue,Nat.zero_mod] using congrArg Fin.val (inj eq))
  have orbit := iter_table hk _ v table
  have ret := Function.isPeriodicPt_minimalPeriod (step 9) base
  rw [least] at ret
  have regular : RegularCycle 8 base := by
    refine ⟨⟨l.length,hk,ret⟩,?_⟩
    intro j
    change OddFixedConsequences.regular 8 ((step 9)^[j] (v (residue hk 0)))
    rw [orbit]
    exact regular_frame ((pos_dilate hq _).mpr (valid.2 _).1) hs (frame hq hs valid _)
  have atPhase : (step 9)^[i.val] base=v i :=
    (orbit i.val).trans (congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt)))
  change RegularCycle 8 (v i) ∧ Function.minimalPeriod (step 9) (v i)=l.length
  rw [←atPhase,Function.minimalPeriod_apply_iterate regular.1,least]
  exact ⟨at_iterate regular i.val,rfl⟩

theorem periodic_unique {n m : ℕ} (cn : RegularCycle 8 n) (cm : RegularCycle 8 m)
    (same : hist 8 n=hist 8 m) : n=m := by
  obtain ⟨k,hk,a⟩ := cn.1
  obtain ⟨p,hp,b⟩ := cm.1
  exact a.eq_of_apply_eq b hk hp (NineFirstTie.equal_step (by decide) same)

theorem listed_realization {q s : ℕ} {r : Row} (hq : 0<q) (hs : 0<s) (bound : mass r≤33)
    (listed : NineCensusTable.listed r=true) :
    ∃! n : ℕ, RegularCycle 8 n ∧ hist 8 n=outer 8 s (decode (dilate q r)) := by
  obtain ⟨l,hl,hr⟩ := List.any_eq_true.mp listed
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (List.contains_iff_mem.mp hr)
  have good := NineCatalogueEdges.valid bound hl
  have cy := (realizes hq hs good i).1
  have shape := frame hq hs good i
  rw [eq] at shape
  exact ⟨_,⟨cy,shape⟩,fun _ h => periodic_unique h.1 cy (h.2.trans shape.symm)⟩

end NineScaledRegular
