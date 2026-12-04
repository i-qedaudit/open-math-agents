import SixStripDrawing

/-! Column colors and rotation of the complete strip drawing. -/
namespace SixStripGeometry
open SixStripData SixStripBits SixColumnCoding SixStripEndpoints SixStripDrawing
open SixWhiteColumns BlackBands FerlandBounds

theorem positions {s j : ℕ} (hj : j<dim s) :
    j<3 ∨ (∃ t<s, ∃ d<4, j=index t d) ∨ (∃ d<3, j=3+4*s+d) := by
  by_cases left : j<3
  · exact Or.inl left
  by_cases middle : j<3+4*s
  · exact Or.inr (Or.inl ⟨(j-3)/4,by omega,(j-3)%4,Nat.mod_lt _ (by decide),by unfold index; omega⟩)
  · exact Or.inr (Or.inr ⟨j-(3+4*s),by unfold dim at hj; omega,by omega⟩)

theorem reflect_pos {s t d : ℕ} (ht : t<s) (hd : d<4) :
    dim s-1-index t d=index (s-1-t) (3-d) := by unfold dim index; omega

theorem rotation {s : ℕ} {a : Layout s} (v : Consistent a) : Symmetric 6 (dim s) (draw a) := by
  intro i hi j hj
  rcases positions hj with left|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · rw [show dim s-1-j=3+4*s+(2-j) by unfold dim; omega,rear _ _ _ (by omega),front _ _ _ left]
    congr 2 <;> omega
  · rw [reflect_pos ht hd,inner _ _ (by omega) (by omega),inner _ _ ht hd,v.turned t ht]
    have row : reverseRow ⟨5-i,by omega⟩=⟨i,hi⟩ := Fin.ext (by dsimp [reverseRow]; omega)
    have off : reversePos ⟨3-d,by omega⟩=⟨d,hd⟩ := Fin.ext (by dsimp [reversePos]; omega)
    have eq := reflect_bit (a.bands t) ⟨5-i,by omega⟩ ⟨3-d,by omega⟩
    rwa [row,off] at eq
  · rw [show dim s-1-(3+4*s+d)=2-d by unfold dim; omega,front _ _ _ (by omega),rear _ _ _ hd]

theorem all_columns {s : ℕ} (a : Layout s) {j : ℕ} (hj : j<dim s) :
    test (fun i => draw a i j) := by
  rcases positions hj with left|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · let z : Fin 10 := ⟨digit a.frame j,digit_lt ..⟩
    have eq : (fun i : Fin 6 => draw a i j)=mask z := funext (fun i => front a i j left)
    rw [eq]
    exact (column_codes z).1
  · let z : Fin 10 := ⟨digit (a.bands t) d,digit_lt ..⟩
    have eq : (fun i : Fin 6 => draw a i (index t d))=mask z := funext (fun i => inner a i ht hd)
    rw [eq]
    exact (column_codes z).1
  · let z : Fin 10 := ⟨digit a.frame (2-d),digit_lt ..⟩
    have eq : (fun i : Fin 6 => draw a i (3+4*s+d))=mask ⟨flip z,flip_small z⟩ := by
      funext i
      rw [rear _ _ _ hd,flip_palette]
      rfl
    rw [eq]
    exact (column_codes _).1

end SixStripGeometry
