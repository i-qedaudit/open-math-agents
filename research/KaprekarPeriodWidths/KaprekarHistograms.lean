import KaprekarNatural
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators

/-! Digit histograms and their connection with ordinary Kaprekar subtraction. -/
namespace KaprekarHistograms
open KaprekarWidth KaprekarDigits KaprekarNatural
abbrev Hist (b : ℕ) := Fin b → ℕ

def digit {b : ℕ} (i : Fin b) : ℤ := i.val
theorem digit_inj {b : ℕ} {i j : Fin b} : digit i = digit j ↔ i=j := by
  simp [digit, Fin.ext_iff]

def unit (b : ℕ) (d : ℤ) : Hist b := fun i => if d = digit i then 1 else 0
def hist (b : ℕ) (w : List ℤ) : Hist b := fun i => w.count (digit i)

@[simp] theorem nil_hist (b : ℕ) : hist b [] = 0 := rfl

theorem cons_hist (b : ℕ) (a : ℤ) (w : List ℤ) : hist b (a::w) = unit b a + hist b w := by
  funext i
  by_cases h : a=digit i <;> simp [hist,unit,h,Pi.add_apply,add_comm]

theorem append_hist (b : ℕ) (v w : List ℤ) : hist b (v++w)=hist b v + hist b w := by
  funext i
  exact List.count_append

theorem replicate_hist (b n : ℕ) (d : ℤ) : hist b (List.replicate n d)=n • unit b d := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,cons_hist,ih,succ_nsmul,add_comm]

def width (b : ℕ) : Hist b →+ ℕ where
  toFun h := ∑ i, h i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem width_hist {b : ℕ} {w : List ℤ} (v : valid b w) : width b (hist b w)=w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := v a (by simp)
    let j : Fin b := ⟨a.toNat,by omega⟩
    have eq : digit j=a := Int.toNat_of_nonneg ha.1
    have weight : width b (unit b a)=1 := by
      simp [width,unit,← eq,digit_inj]
    rw [cons_hist,map_add,weight,ih (fun d hd => v d (by simp [hd]))]
    simp [add_comm]

def blocks {b : ℕ} (h : Hist b) (v : List (Fin b)) : List ℤ :=
  v.flatMap fun i => List.replicate (h i) (digit i)
def spell {b : ℕ} (h : Hist b) := blocks h (List.finRange b)

private theorem block_count {b : ℕ} (h : Hist b) (v : List (Fin b)) (j : Fin b) :
    (blocks h v).count (digit j) = v.count j * h j := by
  induction v with
  | nil => simp [blocks]
  | cons i v ih =>
    change (List.replicate (h i) (digit i) ++ blocks h v).count (digit j) = _
    by_cases eq : i=j
    · subst i; simp [List.count_append,ih,add_mul,add_comm]
    · have ne : digit i ≠ digit j := fun e => eq (digit_inj.mp e)
      simp [List.count_append,List.count_replicate,ih,eq,ne]

theorem hist_spell {b : ℕ} (h : Hist b) : hist b (spell h)=h := by
  funext i
  exact (block_count h (List.finRange b) i).trans (by simp [List.count_finRange])

theorem valid_spell {b : ℕ} (h : Hist b) : valid b (spell h) := by
  intro d hd
  obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hd
  obtain rfl := (List.mem_replicate.mp hm).2
  exact ⟨by simp [digit], by simp [digit]⟩

theorem perm_iff {b : ℕ} {v w : List ℤ} (hv : valid b v) (hw : valid b w) :
    v.Perm w ↔ hist b v = hist b w := by
  refine ⟨fun h => funext (fun _ => h.count_eq _), ?_⟩
  intro h
  apply List.perm_iff_count.mpr
  intro d
  by_cases ok : 0≤d ∧ d<b
  · let j : Fin b := ⟨d.toNat,by omega⟩
    have eq : digit j=d := Int.toNat_of_nonneg ok.1
    simpa only [hist,eq] using congrFun h j
  · have a : d ∉ v := fun hd => ok (hv d hd)
    have c : d ∉ w := fun hd => ok (hw d hd)
    simp [List.count_eq_zero.mpr a,List.count_eq_zero.mpr c]

theorem same_fixed {b : ℕ} {v w : List ℤ} (hv : valid b v) (hw : valid b w)
    (eq : hist b v=hist b w) : fixed b v = fixed b w := by
  have perm := (perm_iff hv hw).mpr eq
  have sig : sorted v=sorted w :=
    ((List.perm_insertionSort _ v).trans (perm.trans (List.perm_insertionSort _ w).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
  simp only [fixed,sig,perm.length_eq]

theorem same_step {b : ℕ} {v w : List ℤ} (hv : valid b v) (hw : valid b w)
    (eq : hist b v=hist b w) : ordinary b v = ordinary b w := congrArg trim (same_fixed hv hw eq)

def advance (b : ℕ) (h : Hist b) : Hist b := hist b (ordinary b (spell h))
def paddedAdvance (b : ℕ) (h : Hist b) : Hist b := hist b (fixed b (spell h))

def encode (b n : ℕ) : Hist b := hist b (digits b n)

theorem step_word {b : ℕ} (w : List ℤ) (hw : valid b w) :
    advance b (hist b w)=hist b (ordinary b w) := by
  unfold advance
  rw [same_step (valid_spell _) hw (hist_spell _)]

theorem padded_step_word {b : ℕ} (w : List ℤ) (hw : valid b w) :
    paddedAdvance b (hist b w)=hist b (fixed b w) := by
  unfold paddedAdvance
  rw [same_fixed (valid_spell _) hw (hist_spell _)]

theorem step_integer {b : ℕ} (hb : 2≤b) (n : ℕ) :
    advance b (encode b n)=encode b (step b n) := by
  simp only [encode,natural_step hb,step_word _ (valid_digits hb n)]

end KaprekarHistograms
