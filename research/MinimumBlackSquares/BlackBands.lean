import FerlandBounds

/-! In a clue-saturated line, every interior band of four contains a black square. -/
namespace BlackBands
open Finset FerlandBounds RectLines
open WeakLines (Line count mem_starts)

def dim (s : ℕ) := 4*s+6
def index (t d : ℕ) := 3+4*t+d
def edge (s u : ℕ) := if u<3 then u else 4*s+u
def band (f : ℕ → ℕ) (t : ℕ) := ∑ d ∈ range 4, f (index t d)
def inside (s : ℕ) (f : ℕ → ℕ) := ∑ t ∈ range s, band f t
def outside (s : ℕ) (f : ℕ → ℕ) := ∑ u ∈ range 6, f (edge s u)
def black (v : Bool) : ℕ := if v then 0 else 1

theorem dim_side (s : ℕ) : dim s=side (s+1) := by unfold dim side; omega

theorem edge_bound {u : ℕ} (s : ℕ) (hu : u<6) : edge s u<dim s := by
  unfold edge dim
  split <;> omega

theorem index_bound {s t d : ℕ} (ht : t<s) (hd : d<4) : index t d<dim s := by
  unfold index dim
  omega

theorem inner_sum (s : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (4*s), f (3+j)=inside s f := by
  induction s with
  | zero => simp [inside]
  | succ s ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    rw [show inside (s+1) f=inside s f+band f s from sum_range_succ ..]
    apply congrArg (fun n => inside s f+n)
    apply sum_congr rfl
    intro i _
    rw [show 3+(4*s+i)=index s i by unfold index; omega]

theorem edge_sum (s : ℕ) (f : ℕ → ℕ) :
    outside s f=(∑ u ∈ range 3, f u)+∑ u ∈ range 3, f (3+4*s+u) := by
  unfold outside
  rw [show 6=3+3 by decide,sum_range_add]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i hi
    simp [edge,mem_range.mp hi]
  · apply sum_congr rfl
    intro i _
    rw [edge,if_neg (by omega : ¬3+i<3),show 4*s+(3+i)=3+4*s+i by omega]

theorem partition (s : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (dim s), f j=inside s f+outside s f := by
  rw [show dim s=3+4*s+3 by unfold dim; omega,sum_range_add,sum_range_add,inner_sum,edge_sum]
  omega

theorem has_black {s t : ℕ} {w : Line} (legal : Minimum 3 (dim s) w)
    (saturated : count (dim s) w=s+1) (ht : t<s) :
    ∃ d<4, w (index t d)=false := by
  obtain ⟨f,mem,dist⟩ := ordered legal
  have stop := (legal _ (mem s (by omega))).1
  have lo := dist 0 (t+1) (by omega)
  have hi := dist (t+1) (s-(t+1)) (by omega)
  rw [show t+1+(s-(t+1))=s by omega] at hi
  simp only [Nat.zero_add] at lo
  obtain ⟨_,_,zero|dark⟩ := mem_starts.mp (mem (t+1) (by omega))
  · omega
  · unfold dim at stop
    refine ⟨f (t+1)-(4*t+4),by omega,?_⟩
    rwa [show index t (f (t+1)-(4*t+4))=f (t+1)-1 by unfold index; omega]

theorem band_lower {s t : ℕ} {w : Line} (legal : Minimum 3 (dim s) w)
    (saturated : count (dim s) w=s+1) (ht : t<s) :
    1 ≤ band (fun j => black (w j)) t := by
  obtain ⟨d,hd,dark⟩ := has_black legal saturated ht
  have le := single_le_sum (s:=range 4) (f:=fun u => black (w (index t u)))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hd)
  simpa [band,dark,black] using le

theorem inside_lower {s : ℕ} {w : Line} (legal : Minimum 3 (dim s) w)
    (saturated : count (dim s) w=s+1) : s ≤ inside s (fun j => black (w j)) := by
  calc
    s = ∑ _t ∈ range s, 1 := by simp
    _ ≤ _ := sum_le_sum (fun t ht => band_lower legal saturated (mem_range.mp ht))

end BlackBands
