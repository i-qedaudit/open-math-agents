import KaprekarMomentGeometry

/-! The number of labels with unrestricted multiplicity in each endpoint window. -/
namespace KaprekarLevelGeometry
open Finset KaprekarImageCodes KaprekarFiberFactors KaprekarMomentTerms KaprekarMomentWindows
open KaprekarMomentGeometry

def broad : Term := ⟨0,false,false⟩
def low : Term := ⟨0,true,false⟩
def high : Term := ⟨0,false,true⟩
def both : Term := ⟨0,true,true⟩

def axes (b a d : ℕ) (c : Term) := (bins b a d c).card
def free (b a d : ℕ) (c : Term) := width b a d c - axes b a d c

theorem axes_eq {b : ℕ} (hb : 2≤b) (a d : ℕ) (c : Term) :
    axes b a d c=min (stop b a d c) (half b) - max (start a d c) (max (a-1) d) := by
  have eq : bins b a d c=Ico (max (start a d c) (max (a-1) d)) (min (stop b a d c) (half b)) := by
    ext j
    simp only [bins,active,mem_inter,mem_Ico,mem_Icc,width]
    unfold KaprekarFiberFactors.interior half
    omega
  rw [axes,eq,Nat.card_Ico]

theorem broad_dims {b a d : ℕ} (hb : 2≤b) (ah : a≤half b) (dh : d≤half b) :
    axes b a d broad=half b-max (a-1) d ∧
    free b a d broad=(rank b-min (a-1) d)-(half b-max (a-1) d) := by
  rw [free,axes_eq hb]
  simp [broad,start,width,stop,lower,half,rank] at *; omega

theorem broad_singleton {b a d : ℕ} (hb : 4≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b) :
    (a=1 ∧ d=half b → axes b a d broad=0 ∧ free b a d broad=rank b) ∧
    (¬(a=1 ∧ d=half b) → free b a d broad<rank b) := by
  obtain ⟨ac,fr⟩ := broad_dims (by omega : 2≤b) ah dh
  unfold half rank at *; omega

theorem broad_multiple {b a d : ℕ} (hb : 4≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b) :
    (a=1 ∧ d=half b-1 → axes b a d broad=1 ∧ free b a d broad=rank b-1) ∧
    (¬(a=1 ∧ d=half b-1) → axes b a d broad=0 ∨ free b a d broad<rank b-1) := by
  obtain ⟨ac,fr⟩ := broad_dims (by omega : 2≤b) ah dh
  unfold half rank at *; omega

theorem low_free {b a d : ℕ} (hb : 4≤b) (pa : 1≤a) (pd : 1≤d)
    (ok : enabled b a d low) : free b a d low<rank b-1 := by
  have range := ok.1 rfl
  rw [free,axes_eq (by omega : 2≤b)]
  simp [low,width,stop,start,lower,half,rank]; omega

theorem high_dims {b a d : ℕ} (hb : 2≤b) (pa : 1≤a) (ok : enabled b a d high) :
    axes b a d high=0 ∧ free b a d high=d-(a-1) := by
  have range := ok.2 rfl
  rw [free,axes_eq hb]
  simp [high,width,stop,start,lower,half,rank]; omega

theorem high_critical {b a d : ℕ} (hb : 4≤b) (pa : 1≤a) (ok : enabled b a d high) :
    (a=1 ∧ d=rank b-1 → free b a d high=rank b-1) ∧
    (¬(a=1 ∧ d=rank b-1) → free b a d high<rank b-1) := by
  have fr := (high_dims (by omega : 2≤b) pa ok).2
  have range := ok.2 rfl
  unfold rank at *; omega

theorem high_exists {b : ℕ} (hb : 4≤b) : enabled b 1 (rank b-1) high := by
  simp [enabled,high,rank]; omega

theorem intersection_empty (b a d : ℕ) : free b a d both=0 := by
  have w : width b a d both=0 := by simp [width,stop,start,both]
  simp [free,w]

end KaprekarLevelGeometry
