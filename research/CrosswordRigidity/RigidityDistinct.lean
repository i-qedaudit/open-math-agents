import RigidityDesign
import RigidityFinite

/-! Ten boundary coordinate types distinguish the thirty-two labeled boards at every size. -/
namespace RigidityDistinct
open BlackBands RigidityDesign RigidityFinite

def place (s i : ℕ) := if i<6 then i else dim s-10+i

theorem place_lt {s i : ℕ} (hs : 1 ≤ s) (hi : i<10) : place s i<dim s := by
  unfold place dim
  split <;> omega

theorem place_tag {s i : ℕ} (hs : 1 ≤ s) (hi : i<10) : tag (dim s) (place s i)=tag 10 i := by
  unfold place tag dim
  split_ifs <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem different_table : ∀ k l : Fin 32, k ≠ l → ∃ i j : Fin 10, grid 10 10 k i j ≠ grid 10 10 l i j := by
  intro k
  fin_cases k <;> decide +kernel

theorem distinct {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {k l : Fin 32}
    (eq : Same (dim r) (dim s) (grid (dim r) (dim s) k) (grid (dim r) (dim s) l)) : k=l := by
  by_contra ne
  obtain ⟨i,j,diff⟩ := different_table k l ne
  have atCell := eq (place r i) (place_lt hr i.isLt) (place s j) (place_lt hs j.isLt)
  exact diff (by simpa only [grid,place_tag hr i.isLt,place_tag hs j.isLt] using atCell)

end RigidityDistinct
