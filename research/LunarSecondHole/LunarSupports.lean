import Mathlib

/-! Additive divisors and the largest possible cofactor of a prescribed degree. -/
namespace LunarSupports
open Finset

def target (N d : ℕ) := (range (N+1)).erase d
def sumset (a b : Finset ℕ) := a.biUnion (fun i => b.image (i+·))
def divides (a t : Finset ℕ) := ∃ b, sumset a b=t
def canonical (a : Finset ℕ) (m d : ℕ) := (range (m+1)).filter (fun j => ∀ i∈a,i+j≠d)

theorem mem_sumset {a b : Finset ℕ} {t : ℕ} :
    t∈sumset a b ↔ ∃ i∈a, ∃ j∈b,i+j=t := by simp [sumset]

theorem mem_target {N d t : ℕ} : t∈target N d ↔ t ≤ N ∧ t≠d := by simp [target]; omega

theorem mem_canonical {a : Finset ℕ} {m d j : ℕ} :
    j∈canonical a m d ↔ j≤ m ∧ ∀ i∈a,i+j≠d := by simp [canonical]

theorem divisor_endpoints {a : Finset ℕ} {N d : ℕ} (hd : 0 < d) (f : divides a (target N d)) :
    0∈a ∧ d∉a := by
  obtain ⟨b,eq⟩ := f
  have z : 0∈sumset a b := eq ▸ mem_target.mpr ⟨by omega,by omega⟩
  obtain ⟨i,hi,j,hj,e⟩ := mem_sumset.mp z
  obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
  refine ⟨hi,fun h => ?_⟩
  have bad : d∈sumset a b := mem_sumset.mpr ⟨d,h,0,hj,by omega⟩
  exact (mem_target.mp (eq ▸ bad)).2 rfl

theorem maximal_cofactor {a : Finset ℕ} {p m d : ℕ} (anchor : p∈a) (bounded : ∀ i∈a,i≤p) :
    divides a (target (p+m) d) ↔ sumset a (canonical a m d)=target (p+m) d := by
  refine ⟨?_,fun eq => ⟨_,eq⟩⟩
  rintro ⟨b,eq⟩
  have sub : b ⊆ canonical a m d := by
    intro j hj
    have mem (i : ℕ) (hi : i∈a) : i+j∈target (p+m) d := eq ▸ mem_sumset.mpr ⟨i,hi,j,hj,rfl⟩
    have h := (mem_target.mp (mem p anchor)).1
    exact mem_canonical.mpr ⟨by omega,fun i hi => (mem_target.mp (mem i hi)).2⟩
  apply Subset.antisymm
  · intro t ht
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sumset.mp ht
    obtain ⟨h1,h2⟩ := mem_canonical.mp hj
    exact mem_target.mpr ⟨Nat.add_le_add (bounded i hi) h1,h2 i hi⟩
  · intro t ht
    obtain ⟨i,hi,j,hj,e⟩ := mem_sumset.mp (eq.symm ▸ ht)
    exact mem_sumset.mpr ⟨i,hi,j,sub hj,e⟩

def offsets (m e : ℕ) := (range (m+1)).filter (fun j => j≤e ∨ 3≤j)
def headSize (a : Finset ℕ) := if 1∈a then 0 else 1

theorem head_bound (a : Finset ℕ) : headSize a ≤ 1 := by unfold headSize; split <;> omega

theorem second_cofactor {a : Finset ℕ} (z : 0∈a) (h : 2∉a) (m : ℕ) :
    canonical a m 2=offsets m (headSize a) := by
  ext j
  simp only [mem_canonical,offsets,mem_filter,mem_range,Nat.lt_succ_iff]
  apply and_congr_right
  intro _
  by_cases one : 1∈a
  · simp only [headSize,if_pos one]
    constructor
    · intro t
      have n := t 0 z
      have o := t 1 one
      omega
    · intro t i hi e
      have : i≠2 := fun v => h (v ▸ hi)
      omega
  · simp only [headSize,if_neg one]
    constructor
    · intro t
      have n := t 0 z
      omega
    · intro t i hi e
      have : i≠2 := fun v => h (v ▸ hi)
      have : i≠1 := fun v => one (v ▸ hi)
      omega

theorem mem_offsets {m e j : ℕ} (he : e≤ m) :
    j∈offsets m e ↔ j≤e ∨ (3≤j ∧ j≤ m) := by simp [offsets]; omega

end LunarSupports
