import RigidityRuns
import RigidityDesign

/-! A line in a design has two end runs and a string of length-three middle runs. -/
namespace RigidityWords
open RigidityProfile RigidityDesign BlackBands
open WeakLines (Line)

structure Shape where
  bits : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
deriving DecidableEq, Repr

def shapes : List Shape := [
  ⟨375,0,0,0,0,0⟩, ⟨999,0,0,1,1,1⟩, ⟨1006,1,1,1,1,1⟩, ⟨1007,0,1,1,1,1⟩,
  ⟨2012,2,2,2,2,2⟩, ⟨2014,1,2,2,2,2⟩, ⟨2015,0,2,2,2,2⟩, ⟨2023,0,0,1,1,2⟩,
  ⟨2030,1,1,1,1,2⟩, ⟨2031,0,1,1,1,2⟩, ⟨3768,3,3,3,3,3⟩, ⟨3804,2,2,2,3,3⟩,
  ⟨3806,1,2,2,3,3⟩, ⟨3807,0,2,2,3,3⟩, ⟨4060,2,2,2,2,3⟩, ⟨4062,1,2,2,2,3⟩,
  ⟨4063,0,2,2,2,3⟩, ⟨4071,0,0,1,1,3⟩, ⟨4078,1,1,1,1,3⟩, ⟨4079,0,1,1,1,3⟩]

def ordered (v : Shape) := v.a ≤ v.b ∧ v.b ≤ v.d ∧ v.d ≤ v.e ∧ v.e ≤ v.f ∧ v.f ≤ 3
instance (v : Shape) : Decidable (ordered v) := by unfold ordered; infer_instance
def paint (v : Shape) (s j : ℕ) := decide
  ((v.a ≤ j ∧ j<3+v.b) ∨ (4+v.d ≤ j ∧ j<4*s+v.d ∧ (j-v.d)%4<3) ∨
    (4*s+v.e ≤ j ∧ j<4*s+3+v.f))

theorem sorted_table : ∀ v ∈ shapes, ordered v := by decide +kernel
theorem sample_table : ∀ v ∈ shapes, ∀ t : Fin 3, ∀ j : Fin (dim (t+1)),
    v.bits.testBit (tag (dim (t+1)) j)=paint v (t+1) j := by decide +kernel

def shapeAgrees (v : Shape) (c : ℕ → Bool) := ∀ j : Fin 12, c j=v.bits.testBit j
instance (v : Shape) (c : ℕ → Bool) : Decidable (shapeAgrees v c) := by unfold shapeAgrees; infer_instance

set_option maxRecDepth 10000 in
theorem row_shapes : ∀ k : Fin 32, ∀ i : Fin 12, ∃ v ∈ shapes, shapeAgrees v (color k i) := by decide +kernel
set_option maxRecDepth 10000 in
theorem col_shapes : ∀ k : Fin 32, ∀ j : Fin 12, ∃ v ∈ shapes, shapeAgrees v (fun i => color k i j) := by decide +kernel

/-- A representative position in the eighteen-cell line with the same boundary and phase. -/
def representative (s j : ℕ) := if j<7 then j else if dim s ≤ j+7 then j-4*(s-3) else 7+(j-7)%4

theorem repr_bound {s j : ℕ} (hs : 3 ≤ s) (hj : j<dim s) : representative s j<dim 3 := by
  unfold representative dim at *
  split_ifs <;> omega

theorem repr_tag {s j : ℕ} (hs : 3 ≤ s) (hj : j<dim s) :
    tag (dim s) j=tag (dim 3) (representative s j) := by
  unfold representative dim tag at *
  split_ifs <;> omega

theorem repr_paint {s j : ℕ} (hs : 3 ≤ s) (hj : j<dim s) {v : Shape} (sorted : ordered v) :
    paint v s j=paint v 3 (representative s j) := by
  obtain ⟨ab,bd,de,ef,last⟩ := sorted
  apply Bool.decide_congr
  unfold representative dim at *
  split_ifs <;> omega

theorem paints {s : ℕ} (hs : 1 ≤ s) {v : Shape} (hv : v ∈ shapes) {j : ℕ} (hj : j<dim s) :
    v.bits.testBit (tag (dim s) j)=paint v s j := by
  by_cases large : 3 ≤ s
  · rw [repr_tag large hj,repr_paint large hj (sorted_table v hv)]
    exact sample_table v hv ⟨2,by decide⟩ ⟨_,repr_bound large hj⟩
  · rcases (show s=1 ∨ s=2 by omega) with rfl|rfl
    · exact sample_table v hv ⟨0,by decide⟩ ⟨_,hj⟩
    · exact sample_table v hv ⟨1,by decide⟩ ⟨_,hj⟩

def profile {v : Shape} (sorted : ordered v) (s : ℕ) : Profile s where
  first i := if i=0 then v.a else if i=s then v.e else v.d
  last i := if i=0 then v.b else if i=s then v.f else v.d
  room := by obtain ⟨_,_,_,_,_⟩ := sorted; intro i hi; split_ifs <;> omega
  gap := by
    obtain ⟨ab,bd,de,ef,top⟩ := sorted
    intro i hi
    simp only [Nat.add_one_ne_zero,if_false,if_neg (Nat.ne_of_lt hi)]
    split_ifs <;> omega

theorem reads_paint {v : Shape} (sorted : ordered v) {s : ℕ} (hs : 1 ≤ s) :
    Reads (profile sorted s) (paint v s) := by
  intro j hj
  rw [paint,decide_eq_true_eq]
  constructor
  · rintro (⟨lo,hi⟩|⟨lo,hi,phase⟩|⟨lo,hi⟩)
    · exact ⟨0,by omega,by simpa [profile] using lo,by simpa [profile] using hi⟩
    · let i := (j-v.d)/4
      have pos : 0 < i := by dsimp [i]; omega
      have upper : i<s := by dsimp [i]; omega
      refine ⟨i,by omega,?_,?_⟩ <;> simp only [profile,if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ s)] <;>
        dsimp [i] <;> omega
    · exact ⟨s,le_rfl,by simpa [profile,show s ≠ 0 by omega] using lo,
        by simpa [profile,show s ≠ 0 by omega] using hi⟩
  · rintro ⟨i,hi,lo,up⟩
    by_cases z : i=0
    · subst i; exact Or.inl ⟨by simpa [profile] using lo,by simpa [profile] using up⟩
    by_cases e : i=s
    · subst i; exact Or.inr (Or.inr ⟨by simpa [profile,z] using lo,by simpa [profile,z] using up⟩)
    · simp [profile,z,e] at lo up
      exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)

theorem legal_line {s : ℕ} (hs : 1 ≤ s) {c : ℕ → Bool} {v : Shape} (hv : v ∈ shapes)
    (realizes : shapeAgrees v c) :
    RectLines.Minimum 3 (dim s) (fun i => c (tag (dim s) i)) ∧
      WeakLines.count (dim s) (fun i => c (tag (dim s) i))=s+1 := by
  have rep : Reads (profile (sorted_table v hv) s) (fun i => c (tag (dim s) i)) := by
    intro j hj
    have eq := realizes ⟨_,tag_lt (by unfold dim; omega) hj⟩
    change c (tag (dim s) j)=_ at eq
    change c (tag (dim s) j)=true ↔ _
    rw [eq,paints hs hv hj]
    exact reads_paint (sorted_table v hv) hs j hj
  exact RigidityRuns.realize rep

end RigidityWords
