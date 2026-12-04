import NineCensusCuts
import LiteralOrbitCertificate

/-! Every transition and every least-period certificate in the finite phase catalogue. -/
namespace NineCatalogueEdges
open NineWidthCore NineArithmeticStep NineCensusTable LiftCore LiftBags LiftFamily
open OddFixedFrame OddFixedConsequences LiteralOrbitCertificate

def succIndex {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val+1<k then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

def prevIndex {k : ℕ} (i : Fin k) : Fin k :=
  if h : 0 < i.val then ⟨i.val-1,by have := i.isLt; omega⟩ else ⟨k-1,by have := i.isLt; omega⟩

theorem succ_prev {k : ℕ} (i : Fin k) : succIndex (prevIndex i)=i := by
  apply Fin.ext
  have bound := i.isLt
  by_cases pos : 0 < i.val
  · have low : i.val-1+1<k := by omega
    simp [prevIndex,pos,succIndex,low]
    omega
  · have high : ¬k-1+1<k := by omega
    simp [prevIndex,pos,succIndex,high]
    omega

theorem prev_succ {k : ℕ} (i : Fin k) : prevIndex (succIndex i)=i := by
  apply Fin.ext
  have bound := i.isLt
  by_cases low : i.val+1<k
  · simp [succIndex,low,prevIndex]
  · have last : k-1=i.val := by omega
    simp [succIndex,low,prevIndex,last]

theorem succ_residue {k : ℕ} (hk : 0<k) (i : Fin k) : succIndex i=residue hk (i.val+1) := by
  apply Fin.ext
  simp only [succIndex,residue]
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have eq : i.val+1=k := by have := i.isLt; omega
    simp [eq]

def correct (l : List Row) : Prop := l.Nodup ∧ ∀ i : Fin l.length,
  positive (l.get i) ∧ edge (l.get i)=some (l.get (succIndex i))

instance (l : List Row) : Decidable (correct l) :=
  inferInstanceAs (Decidable (l.Nodup ∧ ∀ i : Fin l.length,
    positive (l.get i) ∧ edge (l.get i)=some (l.get (succIndex i))))

set_option maxRecDepth 100000 in
private theorem checked : (List.range 34).all (fun M => (cycles M).all (fun l => decide (correct l)))=true := by
  decide +kernel

theorem valid {M : ℕ} {l : List Row} (hm : M≤33) (hl : l∈cycles M) : correct l := by
  have a := List.all_eq_true.mp checked M (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp a l hl)

theorem advances {r y : Row} (step : edge r=some y) :
    ready 8 (decode r) ∧ advance 8 (decode r)=decode y := by
  rw [edge_eq,partialStep] at step
  split at step
  next ok =>
    have dest : next r=y := Option.some.inj step
    have fit : RankRuns.fit 1 8 (runs r) := by norm_num [RankRuns.fit,runs]
    have bd : bounded 8 (asc (advance 8 (decode r))) := by
      intro d hd
      have mem := (Multiset.mem_sort _).mp hd
      change d∈(diffs (asc (decode r))).map (rep 8) at mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
      exact rep_bound (by decide) v
    refine ⟨⟨by rw [sorted]; exact (RankRuns.ordered fit).2,by rw [sorted]; exact ok.1⟩,?_⟩
    have shape := symmetric_profile bd (advance_sym 8 (decode r))
    change advance 8 (decode r)=decode (read (advance 8 (decode r))) at shape
    rwa [count_next,dest] at shape
  next => contradiction

theorem regular_frame {r : Row} {n s : ℕ} (hp : positive r) (hs : 0<s)
    (eq : hist 8 n=outer 8 s (decode r)) : regular 8 n := by
  rcases hp with ⟨h1,h2,h3,h4,h5⟩
  constructor
  · intro j lo hi
    interval_cases j <;> simp [eq,outer,decode,NineTable.profile,Multiset.count_nsmul] <;> omega
  · simp [eq,outer,decode,NineTable.profile,Multiset.count_nsmul]
    omega

end NineCatalogueEdges
