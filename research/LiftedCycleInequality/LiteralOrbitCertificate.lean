import TwoPeriodicCycles

/-! Finite integer certificates for a Kaprekar cycle with its least period and all core multiplicities. -/
namespace LiteralOrbitCertificate
open LiftCore LiftBags LiftRegular KaprekarDigits

/-- Insertion sort gives a structurally recursive specification of the same sorted subtraction. -/
def checkedStep (b n : ℕ) : ℕ :=
  let s := (Nat.digits b n).insertionSort (· ≤ ·)
  Nat.ofDigits b s - Nat.ofDigits b s.reverse

theorem step_eq_checked (b n : ℕ) : step b n=checkedStep b n := by
  rw [step,sortedDigits,List.mergeSort_eq_insertionSort (· ≤ ·)]
  rfl

def coreWord (B n : ℕ) : List ℤ :=
  ((KaprekarNatural.digits (B+1) n).erase 0).erase (B:ℤ)

def coreCounts (B n : ℕ) : List ℕ :=
  (List.range B).map (fun i => (coreWord B n).count ((i+1:ℕ):ℤ))

def checks (B n : ℕ) : Bool :=
  let w := coreWord B n
  let counts := coreCounts B n
  w.all (fun d => decide (1≤d ∧ d≤(B:ℤ))) &&
    counts.all (fun k => decide (0<k)) &&
    (counts.foldr Nat.gcd 0 == 1) &&
    decide (bag (KaprekarNatural.digits (B+1) n)={0}+bag w+{(B:ℤ)})

private theorem divides_fold (d : ℕ) (l : List ℕ) (h : ∀ k∈l, d∣k) :
    d∣l.foldr Nat.gcd 0 := by
  induction l with
  | nil => exact dvd_zero _
  | cons a l ih =>
    exact Nat.dvd_gcd (h a (by simp)) (ih (fun k hk => h k (by simp [hk])))

theorem proper_of_checks {B n : ℕ} (ok : checks B n=true) : primitiveProper (B+1) n := by
  simp only [checks,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨bd,positive⟩,gcdOne⟩,frame⟩ := ok
  let w := coreWord B n
  have entry (j : ℕ) (lo : 0<j) (hi : j≤B) : w.count (j:ℤ)∈coreCounts B n := by
    apply List.mem_map.mpr
    exact ⟨j-1,List.mem_range.mpr (by omega),by rw [show j-1+1=j by omega]⟩
  refine ⟨bag w,?_,⟨?_,?_⟩,frame⟩
  · intro d hd
    exact bd d ((Multiset.mem_sort _).mp hd)
  · intro j lo hi
    simpa only [Multiset.coe_count] using positive _ (entry j lo hi)
  · intro d divs
    apply Nat.eq_one_of_dvd_one
    rw [←gcdOne]
    apply divides_fold
    intro k hk
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hk
    have hi := List.mem_range.mp mem
    simpa only [Multiset.coe_count,w] using divs (i+1) (by omega) (by omega)

def residue {k : ℕ} (hk : 0<k) (j : ℕ) : Fin k := ⟨j%k,Nat.mod_lt _ hk⟩

theorem iter_table {α : Type*} {k : ℕ} (hk : 0<k) (f : α → α) (v : Fin k → α)
    (advance : ∀ i : Fin k, f (v i)=v (residue hk (i.val+1))) (j : ℕ) :
    f^[j] (v (residue hk 0))=v (residue hk j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,advance]
    apply congrArg v
    apply Fin.ext
    exact Nat.mod_add_mod j k 1

theorem least_table {α : Type*} {k : ℕ} (hk : 0<k) (f : α → α) (v : Fin k → α)
    (advance : ∀ i : Fin k, f (v i)=v (residue hk (i.val+1)))
    (distinct : ∀ i : Fin k, i.val ≠ 0 → v i ≠ v (residue hk 0)) :
    Function.minimalPeriod f (v (residue hk 0))=k := by
  let x := v (residue hk 0)
  have orbit := iter_table hk f v advance
  have ret : Function.IsPeriodicPt f k x := by
    change f^[k] (v (residue hk 0))=_
    rw [orbit]
    exact congrArg v (Fin.ext (by simp [residue]))
  have pos := ret.minimalPeriod_pos hk
  have le := ret.minimalPeriod_le hk
  change Function.minimalPeriod f x=k
  by_contra neq
  have lt : Function.minimalPeriod f x<k := by omega
  let i := residue hk (Function.minimalPeriod f x)
  have val : i.val=Function.minimalPeriod f x := Nat.mod_eq_of_lt lt
  have id := orbit (Function.minimalPeriod f x)
  change f^[Function.minimalPeriod f x] x=v i at id
  rw [Function.iterate_minimalPeriod] at id
  exact distinct i (by omega) id.symm

theorem cycle_of_table {B k width : ℕ} (hk : 0<k) (v : Fin k → ℕ)
    (transition : ∀ i : Fin k, checkedStep (B+1) (v i)=v (residue hk (i.val+1)))
    (distinct : ∀ i : Fin k, i.val ≠ 0 → v i ≠ v (residue hk 0))
    (valid : ∀ i : Fin k, checks B (v i)=true)
    (positive : 0<v (residue hk 0))
    (lengths : ∀ i : Fin k, (Nat.digits (B+1) (v i)).length=width) :
    TwoPeriodicCycles.primitiveCycle (B+1) k width (v (residue hk 0)) ∧
      ∀ j : ℕ, (Nat.digits (B+1) ((step (B+1))^[j] (v (residue hk 0)))).length=width := by
  have advance (i : Fin k) : step (B+1) (v i)=v (residue hk (i.val+1)) :=
    (step_eq_checked _ _).trans (transition i)
  have orbit := iter_table hk _ v advance
  exact ⟨⟨positive,lengths _,least_table hk _ v advance distinct,
    fun j => orbit j ▸ proper_of_checks (valid _)⟩,fun j => orbit j ▸ lengths _⟩

/-- Direct finite test of all ordered prefix and suffix endpoints in the ordinary digit word. -/
def passes (b n : ℕ) : Bool :=
  let ds := Nat.digits b n
  (List.range b).all fun i => (List.range b).all fun u =>
    let low := ds.countP (fun d => decide (d ≤ i))
    let high := ds.countP (fun d => decide (u ≤ d))
    decide (i < u → low ≠ high)

theorem passes_iff (b n : ℕ) : passes b n=true ↔ FixedCounter.inequality b n := by
  simp only [passes,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro ok i u sep
    exact ok i.val i.isLt u.val u.isLt sep
  · intro ok i ib u ub sep
    exact ok ⟨i,ib⟩ ⟨u,ub⟩ sep

end LiteralOrbitCertificate
