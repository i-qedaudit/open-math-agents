import ElevenAlignedRows
import OddFixedUnitGap

/-! Core digit counts and realization for every pair of positive parameters. -/
namespace ElevenFixedCore
open KaprekarDigits LiftCore LiftBags OddFixedPairs OddCutRows ElevenAlignedRows OddFixedFrame

def lower (c e : ℕ) := bag (word (c+min c e) (c+e-min c e) (c+min c e) e)
def core (c e : ℕ) := halves 5 (lower c e) (2*c) c
def number11 (s c e : ℕ) := number 10 s (core c e)

theorem small (c e : ℕ) : ∀ j∈lower c e, 1 ≤ j ∧ j < 5 := by
  intro j h
  change j∈word _ _ _ _ at h
  simp only [word,List.mem_append,List.mem_replicate] at h
  omega

private theorem large_lower (c u : ℕ) :
    lower c (c+u)=bag (word (2*c) (c+u) (2*c) (c+u)) := by
  unfold lower
  rw [min_eq_left (by omega),show c+(c+u)-c=c+u by omega,two_mul]

private theorem short_lower (e d : ℕ) :
    lower (e+d) e=bag (word (e+d+e) (e+d) (e+d+e) e) := by
  unfold lower
  rw [min_eq_right (by omega),Nat.add_sub_cancel]

private theorem cons_blocks (r : Run) (l : List Run) (f : ℤ → ℤ → ℤ) :
    bag (blocks (r::l) f)=r.1 • {f r.2.1 r.2.2}+bag (blocks l f) := by
  change bag (List.replicate _ _++blocks l f)=_
  rw [bag_append,bag_replicate]

private theorem nil_blocks (f : ℤ → ℤ → ℤ) : bag (blocks [] f)=0 := rfl

theorem closed (c e : ℕ) : advance 10 (core c e)=core c e := by
  change advance (2*(5:ℤ)) (halves 5 (lower c e) (2*c) c)=halves 5 (lower c e) (2*c) c
  rw [core_step (m:=5) (by decide) (small c e) c]
  by_cases h : c ≤ e
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [large_lower,large_rows]
    simp only [halves,large,cons_blocks,nil_blocks,word,bag_append,bag_replicate,
      Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,two_mul,add_nsmul,add_zero]
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton]
    norm_num1
    ring
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [short_lower,short_rows]
    simp only [halves,short,cons_blocks,nil_blocks,word,bag_append,bag_replicate,
      Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,two_mul,add_nsmul,add_zero]
    apply Multiset.ext.mpr
    intro j
    simp only [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton]
    norm_num1
    ring

theorem prepared {c e : ℕ} (hc : 0 < c) (he : 0 < e) : ready 10 (core c e) := by
  refine ⟨OddFixedUnitGap.bounded_halves (by decide) (small c e) _,?_⟩
  apply OddFixedUnitGap.one (m:=5) (by decide) (small c e) _ hc
  change (4:ℤ)∈word _ _ _ e
  simp [word,List.mem_replicate,he.ne']

theorem realize {s c e : ℕ} (hs : 0 < s) (hc : 0 < c) (he : 0 < e) :
    KaprekarNatural.digits 11 (number11 s c e)=digitsWord 10 s (core c e) ∧
    hist 10 (number11 s c e)=outer 10 s (core c e) ∧ step 11 (number11 s c e)=number11 s c e :=
  OddFixedFrame.realize (by decide) hs (prepared hc he) (closed c e)

def digitCopies (c e : ℕ) : ℕ → ℕ
  | 1 | 3 | 7 | 9 => c+min c e
  | 2 | 8 => c+e-min c e
  | 4 | 6 => e
  | 5 => 2*c
  | 10 => c
  | _ => 0

theorem core_digit (c e j : ℕ) (hi : j ≤ 10) : (core c e).count (j:ℤ)=digitCopies c e j := by
  interval_cases j <;> norm_num [core,halves,lower,word,bag_append,bag_replicate,Multiset.map_add,
    Multiset.map_nsmul,Multiset.map_singleton,Multiset.count_add,Multiset.count_nsmul,digitCopies]

theorem core_positive {c e : ℕ} (hc : 0 < c) (he : 0 < e) {j : ℕ} (lo : 0 < j) (hi : j ≤ 10) :
    0 < (core c e).count (j:ℤ) := by
  rw [core_digit _ _ _ hi]
  interval_cases j <;> simp [digitCopies] <;> omega

end ElevenFixedCore
