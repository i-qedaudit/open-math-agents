import FerlandHoles

/-! Staggered black marks for a six-row rectangle and their reflected partners. -/
namespace FerlandMarks
open Finset FerlandHoles

def offset (s : ℕ) (lower : Bool) (i : ℕ) := if lower then
  (if 2*(i+1)<s+1 then 2 else 3) else (if 2*(i+1) ≤ s+1 then 0 else 1)

def mark (s : ℕ) (lower : Bool) (i : ℕ) := 4*i+3+offset s lower i
def marks (s : ℕ) (lower : Bool) := (range s).image (mark s lower)
def width (s : ℕ) := 4*s+6

theorem mark_mono (s : ℕ) (lower : Bool) {i j : ℕ} (h : i<j) : mark s lower i+4 ≤ mark s lower j := by
  cases lower <;> simp only [mark,offset,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> omega

theorem mark_inj (s : ℕ) (lower : Bool) : Function.Injective (mark s lower) := by
  intro i j eq
  rcases lt_trichotomy i j with less|same|more
  · have := mark_mono s lower less; omega
  · exact same
  · have := mark_mono s lower more; omega

theorem mark_room {s i : ℕ} (lower : Bool) (hi : i<s) :
    3 ≤ mark s lower i ∧ mark s lower i+4 ≤ width s := by
  cases lower <;> simp only [mark,offset,width,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> omega

theorem mark_reflect {s i : ℕ} (lower : Bool) (hi : i<s) :
    mark s (!lower) (s-1-i)=width s-1-mark s lower i := by
  cases lower <;> simp only [mark,offset,width,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;>
    split_ifs <;> omega

theorem different_rows (s i j : ℕ) : mark s false i+2 ≤ mark s true j ∨ mark s true j+2 ≤ mark s false i := by
  simp only [mark,offset,Bool.false_eq_true,if_false,if_true]
  split_ifs <;> omega

theorem mem_marks {s j : ℕ} {lower : Bool} : j ∈ marks s lower ↔ ∃ i<s, mark s lower i=j := by
  simp only [marks,mem_image,mem_range]

theorem reflected_mem {s j : ℕ} (lower : Bool) (hj : j<width s) :
    width s-1-j ∈ marks s (!lower) ↔ j ∈ marks s lower := by
  rw [mem_marks,mem_marks]
  constructor
  · rintro ⟨i,hi,eq⟩
    refine ⟨s-1-i,by omega,?_⟩
    have h := mark_reflect (!lower) hi
    simp only [Bool.not_not] at h
    rw [h,eq]
    omega
  · rintro ⟨i,hi,rfl⟩
    exact ⟨s-1-i,by omega,mark_reflect lower hi⟩

theorem apart {s a b : ℕ} (ha : a ∈ marks s false) (hb : b ∈ marks s true) : a+2 ≤ b ∨ b+2 ≤ a := by
  obtain ⟨i,_,rfl⟩ := mem_marks.mp ha
  obtain ⟨j,_,rfl⟩ := mem_marks.mp hb
  exact different_rows s i j

theorem row_profile (s : ℕ) (lower : Bool) :
    RectLines.Minimum 3 (width s) (line (marks s lower)) ∧ WeakLines.count (width s) (line (marks s lower))=s+1 := by
  have room (i : ℕ) (hi : i ∈ marks s lower) : 3 ≤ i ∧ i+4 ≤ width s := by
    obtain ⟨j,hj,rfl⟩ := mem_marks.mp hi
    exact mark_room lower hj
  have gap (i : ℕ) (hi : i ∈ marks s lower) (j : ℕ) (hj : j ∈ marks s lower) (lt : i<j) : i+4 ≤ j := by
    obtain ⟨u,_,rfl⟩ := mem_marks.mp hi
    obtain ⟨v,_,rfl⟩ := mem_marks.mp hj
    rcases lt_trichotomy u v with less|rfl|more
    · exact mark_mono s lower less
    · omega
    · have := mark_mono s lower more; omega
  have both := profile (n:=width s) (by unfold width; omega) room gap
  simpa [marks,card_image_of_injective _ (mark_inj s lower)] using both

end FerlandMarks
