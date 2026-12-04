import FramedPeriodicNumber
import NineCatalogueEdges
import NineFirstTie

/-! Construct all ordinary cycles in the finite catalogue and recover their exact periods. -/
namespace NineCensusRealization
open KaprekarDigits RegularCycleCore PeriodicCoreFrame OddFixedFrame NineWidthCore NineCensusTable
open NineCatalogueEdges LiteralOrbitCertificate

theorem realizes {M s : ℕ} {l : List Row} (hm : M≤33) (member : l∈cycles M) (hs : 0<s)
    (i : Fin l.length) : ∃! n : ℕ, RegularCycle 8 n ∧ hist 8 n=outer 8 s (decode (l.get i)) ∧
      Function.minimalPeriod (step 9) n=l.length := by
  have hk : 0<l.length := Nat.zero_lt_of_lt i.isLt
  obtain ⟨distinct,edges⟩ := valid hm member
  let v := fun j : Fin l.length => number 8 s (decode (l.get (prevIndex j)))
  have transition (j : Fin l.length) := advances (edges j).2
  have frame (j : Fin l.length) : hist 8 (v j)=outer 8 s (decode (l.get j)) := by
    have out := (FramedPeriodicNumber.output (by decide) hs (transition (prevIndex j)).1).2
    change hist 8 (v j)=outer 8 s (LiftBags.advance 8 (decode (l.get (prevIndex j)))) at out
    rwa [(transition (prevIndex j)).2,succ_prev] at out
  have stepTable (j : Fin l.length) : step 9 (v j)=v (residue hk (j.val+1)) := by
    rw [←succ_residue hk j]
    change step 9 (v j)=number 8 s (decode (l.get (prevIndex (succIndex j))))
    rw [prev_succ]
    exact FramedPeriodicNumber.step_from (by decide) hs (transition j).1 (frame j)
  have inj : Function.Injective v := by
    intro a b eq
    have shape := congrArg (hist 8) eq
    rw [frame,frame] at shape
    simp only [outer,add_left_inj,add_right_inj] at shape
    exact distinct.injective_get (by simpa only [read_decode] using congrArg read shape)
  let first := v (residue hk 0)
  have least : Function.minimalPeriod (step 9) first=l.length := by
    apply least_table hk _ v stepTable
    intro j ne eq
    apply ne
    have h := congrArg Fin.val (inj eq)
    simpa only [residue,Nat.zero_mod] using h
  have orbit := iter_table hk _ v stepTable
  have ret := Function.isPeriodicPt_minimalPeriod (step 9) first
  rw [least] at ret
  have initial : RegularCycle 8 first := by
    refine ⟨⟨l.length,hk,ret⟩,?_⟩
    intro j
    change OddFixedConsequences.regular 8 ((step 9)^[j] (v (residue hk 0)))
    rw [orbit]
    exact regular_frame (edges _).1 hs (frame _)
  have phase : (step 9)^[i.val] first=v i := by
    rw [show (step 9)^[i.val] first=v (residue hk i.val) from orbit i.val]
    exact congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have cy : RegularCycle 8 (v i) := phase ▸ at_iterate initial i.val
  have period : Function.minimalPeriod (step 9) (v i)=l.length := by
    rw [←phase,Function.minimalPeriod_apply_iterate initial.1,least]
  refine ⟨v i,⟨cy,frame i,period⟩,?_⟩
  rintro n ⟨other,same,_⟩
  obtain ⟨k,kp,a⟩ := other.1
  obtain ⟨t,tp,b⟩ := cy.1
  exact a.eq_of_apply_eq b kp tp (NineFirstTie.equal_step (by decide) (same.trans (frame i).symm))

/-- Disjointness of all the rows at a mass and consistency with the mass index. -/
theorem well_indexed {M : ℕ} (hm : M≤33) :
    (cycles M).flatten.Nodup ∧ (cycles M).all (fun l => !l.isEmpty && l.all (fun r => mass r==M))=true := by
  have h : (List.range 34).all (fun m => decide (cycles m).flatten.Nodup &&
      (cycles m).all (fun l => !l.isEmpty && l.all (fun r => mass r==m)))=true := by decide +kernel
  exact (by simpa using List.all_eq_true.mp h M (List.mem_range.mpr (by omega)))

def coreCycles (M : ℕ) := (cycles M).length
def corePhases (M : ℕ) := (cycles M).flatten.length

theorem totals :
    ((List.range 34).map coreCycles).sum=25 ∧ ((List.range 34).map corePhases).sum=122 ∧
    ((List.range 34).map (fun m => (35-m)/2*coreCycles m)).sum=101 ∧
    ((List.range 34).map (fun m => (35-m)/2*corePhases m)).sum=471 := by decide +kernel

end NineCensusRealization
