import FerlandHoles

/-! Black marks on opposite three-row bands with a repeated white middle column. -/
namespace SixMarks
open Finset FerlandHoles

def width (s d : ℕ) := 4*s+5+d
def raw (lower : Bool) (i : ℕ) := 4*i+3+(if lower then 2 else 0)
def stretch (s d j : ℕ) := if j<2*(s+1) then j else j+d
def mark (s d : ℕ) (lower : Bool) (i : ℕ) := stretch s d (raw lower i)
def marks (s d : ℕ) (lower : Bool) := (range s).image (mark s d lower)

theorem monotone_gap (s d : ℕ) {i j : ℕ} (h : i ≤ j) : stretch s d i+(j-i) ≤ stretch s d j := by
  unfold stretch
  split_ifs <;> omega

theorem mark_mono (s d : ℕ) (lower : Bool) {i j : ℕ} (h : i<j) : mark s d lower i+4 ≤ mark s d lower j := by
  have rawGap : raw lower i+4 ≤ raw lower j := by unfold raw; omega
  exact (by have := monotone_gap s d (i:=raw lower i) (j:=raw lower j) (by omega); unfold mark; omega)

theorem mark_inj (s d : ℕ) (lower : Bool) : Function.Injective (mark s d lower) := by
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · have := mark_mono s d lower lt; omega
  · exact same
  · have := mark_mono s d lower gt; omega

theorem mark_room {s i : ℕ} (d : ℕ) (lower : Bool) (hi : i<s) :
    3 ≤ mark s d lower i ∧ mark s d lower i+4 ≤ width s d := by
  cases lower <;> simp only [width,mark,stretch,raw,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> omega

theorem reflected {s i : ℕ} (d : ℕ) (lower : Bool) (hi : i<s) :
    mark s d (!lower) (s-1-i)=width s d-1-mark s d lower i := by
  cases lower <;> simp only [mark,stretch,raw,width,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;>
    split_ifs <;> omega

theorem separation (s d i j : ℕ) : mark s d false i+2 ≤ mark s d true j ∨ mark s d true j+2 ≤ mark s d false i := by
  have gap : raw false i+2 ≤ raw true j ∨ raw true j+2 ≤ raw false i := by simp [raw]; omega
  unfold mark
  rcases gap with a|b
  · left; have := monotone_gap s d (i:=raw false i) (j:=raw true j) (by omega); omega
  · right; have := monotone_gap s d (i:=raw true j) (j:=raw false i) (by omega); omega

theorem mem_marks {s d j : ℕ} {lower : Bool} : j ∈ marks s d lower ↔ ∃ i<s, mark s d lower i=j := by
  simp only [marks,mem_image,mem_range]

theorem reflected_mem {s d j : ℕ} (lower : Bool) (hj : j<width s d) :
    width s d-1-j ∈ marks s d (!lower) ↔ j ∈ marks s d lower := by
  rw [mem_marks,mem_marks]
  constructor
  · rintro ⟨i,hi,eq⟩
    refine ⟨s-1-i,by omega,?_⟩
    have h := reflected d (!lower) hi
    simp only [Bool.not_not] at h
    rw [h,eq]
    omega
  · rintro ⟨i,hi,rfl⟩
    exact ⟨s-1-i,by omega,reflected d lower hi⟩

theorem apart {s d i j : ℕ} (a : i ∈ marks s d false) (b : j ∈ marks s d true) : i+2 ≤ j ∨ j+2 ≤ i := by
  obtain ⟨x,_,rfl⟩ := mem_marks.mp a
  obtain ⟨y,_,rfl⟩ := mem_marks.mp b
  exact separation s d x y

theorem profile (s d : ℕ) (lower : Bool) :
    RectLines.Minimum 3 (width s d) (line (marks s d lower)) ∧ WeakLines.count (width s d) (line (marks s d lower))=s+1 := by
  have room (i : ℕ) (hi : i ∈ marks s d lower) : 3 ≤ i ∧ i+4 ≤ width s d := by
    obtain ⟨j,hj,rfl⟩ := mem_marks.mp hi
    exact mark_room d lower hj
  have gap (i : ℕ) (hi : i ∈ marks s d lower) (j : ℕ) (hj : j ∈ marks s d lower) (ij : i<j) : i+4 ≤ j := by
    obtain ⟨x,_,rfl⟩ := mem_marks.mp hi
    obtain ⟨y,_,rfl⟩ := mem_marks.mp hj
    rcases lt_trichotomy x y with lt|rfl|gt
    · exact mark_mono s d lower lt
    · omega
    · have := mark_mono s d lower gt; omega
  have both := FerlandHoles.profile (n:=width s d) (by unfold width; omega) room gap
  simpa [marks,card_image_of_injective _ (mark_inj s d lower)] using both

end SixMarks
