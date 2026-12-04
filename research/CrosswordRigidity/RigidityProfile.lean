import RigidityBands
import SixColumnShape

/-! A saturated line is a sequence of white intervals controlled by three units of slack. -/
namespace RigidityProfile
open Finset BlackBands RectLines
open WeakLines (Line starts count mem_starts)

structure Profile (s : ℕ) where
  first : ℕ → ℕ
  last : ℕ → ℕ
  room : ∀ i ≤ s, first i ≤ last i ∧ last i ≤ 3
  gap : ∀ i<s, last i ≤ first (i+1)

def Reads {s : ℕ} (p : Profile s) (w : Line) : Prop := ∀ j<dim s,
  w j=true ↔ ∃ i ≤ s, 4*i+p.first i ≤ j ∧ j<4*i+3+p.last i

theorem Profile.ordered {s : ℕ} (p : Profile s) {i j : ℕ} (ij : i ≤ j) (js : j ≤ s) :
    p.first i ≤ p.last j := by
  have mono : MonotoneOn p.first (Set.Iic s) := by
    intro x hx y hy xy
    change x ≤ s at hx
    change y ≤ s at hy
    induction y, xy using Nat.le_induction with
    | base => exact le_rfl
    | succ y h ih => exact (ih (by omega)).trans ((p.room y (by omega)).1.trans (p.gap y (by omega)))
  exact (mono (by exact ij.trans js) (by exact js) ij).trans (p.room j js).1

theorem exists_profile {s : ℕ} {w : Line} (ok : Minimum 3 (dim s) w)
    (sat : count (dim s) w=s+1) : ∃ p : Profile s, Reads p w := by
  classical
  obtain ⟨f,mem,travel⟩ := RectLines.ordered ok
  have bounds (i : ℕ) (hi : i ≤ s) : 4*i ≤ f i ∧ f i ≤ 4*i+3 := by
    have last := (ok _ (mem s (by omega))).1
    have lo := travel 0 i (by omega)
    have up := travel i (s-i) (by omega)
    rw [show i+(s-i)=s by omega] at up
    simp only [Nat.zero_add] at lo
    unfold dim at last
    omega
  have strict {i j : ℕ} (ij : i<j) (js : j ≤ s) : f i<f j := by
    have z := travel i (j-i) (by omega)
    rw [show i+(j-i)=j by omega] at z
    omega
  have images : (range (s+1)).image f=starts (dim s) w := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem _ (by simpa [sat] using mem_range.mp hi)
    · have inj : Set.InjOn f (range (s+1)) := by
        intro i hi j hj eq
        have a : i<s+1 := mem_range.mp hi
        have b : j<s+1 := mem_range.mp hj
        rcases lt_trichotomy i j with lt|eq'|gt
        · exact False.elim ((strict lt (by omega)).ne eq)
        · exact eq'
        · exact False.elim ((strict gt (by omega)).ne eq.symm)
      rw [card_image_of_injOn inj,card_range]
      exact sat.le
  let stop (i j : ℕ) := f i ≤ j ∧ (j=dim s ∨ w j=false)
  let finish (i : ℕ) := if hi : i ≤ s then Nat.find (show ∃ j, stop i j from
    ⟨dim s,(by have := (ok _ (mem i (by omega))).1; omega),Or.inl rfl⟩) else 0
  have spec (i : ℕ) (hi : i ≤ s) : stop i (finish i) := by
    simp only [finish,dif_pos hi]
    exact Nat.find_spec _
  have minimal (i j : ℕ) (hi : i ≤ s) (hj : stop i j) : finish i ≤ j := by
    simp only [finish,dif_pos hi]
    exact Nat.find_min' _ hj
  have fits (i : ℕ) (hi : i ≤ s) : finish i ≤ dim s :=
    minimal _ _ hi ⟨by have := (ok _ (mem i (by omega))).1; omega,Or.inl rfl⟩
  have length (i : ℕ) (hi : i ≤ s) : f i+3 ≤ finish i := by
    obtain ⟨lo,edge|black⟩ := spec i hi
    · rw [edge]; exact (ok _ (mem i (by omega))).1
    · by_contra! bad
      have white := (ok _ (mem i (by omega))).2 _ lo bad
      simp [black] at white
  have sep (i : ℕ) (hi : i<s) : finish i<f (i+1) := by
    have lt := strict (i:=i) (j:=i+1) (by omega) (by omega)
    obtain ⟨_,_,zero|dark⟩ := mem_starts.mp (mem (i+1) (by omega))
    · omega
    · have z := minimal i (f (i+1)-1) (by omega) ⟨by omega,Or.inr dark⟩
      omega
  have endbound (i : ℕ) (hi : i ≤ s) : finish i ≤ 4*i+6 := by
    rcases lt_or_eq_of_le hi with lt|rfl
    · have a := sep i lt
      have b := bounds (i+1) (by omega)
      omega
    · exact fits i (by omega)
  let p : Profile s := {
    first := fun i => f i-4*i
    last := fun i => finish i-(4*i+3)
    room := by
      intro i hi
      have a := bounds i hi
      have b := endbound i hi
      have c := length i hi
      omega
    gap := by
      intro i hi
      have a := sep i hi
      have b := bounds (i+1) (by omega)
      omega }
  refine ⟨p,?_⟩
  intro j hj
  constructor
  · intro live
    obtain ⟨a,ha,lo,whites⟩ := SixColumnShape.covering hj live
    rw [←images] at ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have bound : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
    have lo' := bounds i bound
    have len := length i bound
    have lt : j<finish i := by
      by_contra! early
      obtain ⟨start,edge|dark⟩ := spec i bound
      · omega
      · have white := whites (finish i) start early
        simp [dark] at white
    exact ⟨i,bound,by dsimp [p]; omega,by dsimp [p]; omega⟩
  · rintro ⟨i,hi,low,up⟩
    dsimp [p] at low up
    have a := bounds i hi
    have b := length i hi
    cases c : w j with
    | true => rfl
    | false =>
      have le := minimal i j hi ⟨by omega,Or.inr c⟩
      omega

end RigidityProfile
