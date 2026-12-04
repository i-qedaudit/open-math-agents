import RigidityDesign

/-! A line of length 4s+6 is covered by overlapping short intervals of four possible types. -/
namespace RigidityWindows
open RigidityDesign BlackBands

def origin (t : ℕ) := if t=0 then 0 else 4*t+2
def kind (s t : ℕ) := if s=1 then 0 else if t=0 then 1 else if t+1=s then 3 else 2
def size (a : ℕ) := if a=0 then 10 else if a=2 then 6 else 8
def label (a i : ℕ) := if a=0 then (if i<6 then i else i+2) else if a=1 then i else
  if a=2 ∨ i<4 then 4+(i+2)%4 else i+4

theorem kind_lt (s t : ℕ) : kind s t<4 := by unfold kind; split_ifs <;> decide
theorem size_lo (a : ℕ) : 1<size a := by unfold size; split_ifs <;> decide
theorem size_hi (a : ℕ) : size a ≤ 10 := by unfold size; split_ifs <;> decide

theorem in_bounds {s t i : ℕ} (ht : t<s) (hi : i<size (kind s t)) : origin t+i<dim s := by
  unfold origin kind size dim at *
  split_ifs at * <;> omega

theorem tag_local {s t i : ℕ} (ht : t<s) (hi : i<size (kind s t)) :
    tag (dim s) (origin t+i)=label (kind s t) i := by
  unfold tag dim origin kind size label at *
  split_ifs at * <;> omega

theorem cover {s j : ℕ} (hs : 1 ≤ s) (hj : j<dim s) :
    ∃ t<s, ∃ i<size (kind s t), origin t+i=j := by
  by_cases one : s=1
  · subst s
    exact ⟨0,by decide,j,hj,by simp [origin]⟩
  by_cases low : j<6
  · exact ⟨0,by omega,j,by simp [kind,size,one]; omega,by simp [origin]⟩
  let t := min ((j-2)/4) (s-1)
  have ht : t<s := by dsimp [t]; omega
  have pos : t ≠ 0 := by dsimp [t]; omega
  refine ⟨t,ht,j-origin t,?_,?_⟩
  · unfold origin kind size
    simp only [if_neg one,if_neg pos]
    dsimp [t,dim] at *
    split_ifs <;> omega
  · unfold origin
    rw [if_neg pos]
    dsimp [t]
    omega

theorem overlap {s t : ℕ} (ht : t+1<s) :
    ∃ i<size (kind s t), origin t+i=origin (t+1)+1 := by
  have many : s ≠ 1 := by omega
  by_cases first : t=0
  · subst t
    exact ⟨7,by simp [kind,size,many],by decide⟩
  · refine ⟨5,?_,?_⟩
    · simp [kind,size,many,first,show t+1 ≠ s by omega]
    · simp [origin,first]
      omega

end RigidityWindows
