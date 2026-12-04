import RigidityLineClauses
import RigidityKernel1010
import RigidityKernel1014
import RigidityKernel1410
import RigidityKernel1414

/-! Every admissible projection equals one of 32 specified bit patterns. -/
namespace RigidityFinite
open BlackBands FerlandBounds RigidityProjection RigidityClauses RigidityCorners RigidityRup
open RigidityDesign RigidityLineClauses
open WeakGrid (Board transpose)

def Same (h w : ℕ) (a b : Board) := ∀ i<h, ∀ j<w, a i j=b i j

set_option maxRecDepth 16000 in
theorem input₁ : (formula 10 10).toArray=RigidityKernel1010.input := by decide +kernel
set_option maxRecDepth 16000 in
theorem input₂ : (formula 10 14).toArray=RigidityKernel1014.input := by decide +kernel
set_option maxRecDepth 16000 in
theorem input₃ : (formula 14 10).toArray=RigidityKernel1410.input := by decide +kernel
set_option maxRecDepth 16000 in
theorem input₄ : (formula 14 14).toArray=RigidityKernel1414.input := by decide +kernel

theorem conflict {h w : ℕ} (hh : h=10 ∨ h=14) (hw : w=10 ∨ w=14)
    (a : ℕ → Bool) (valid : ∀ c ∈ formula h w, Holds a c) : False := by
  have lifted : ∀ c ∈ (formula h w).toArray, Holds a c := by simpa using valid
  rcases hh with rfl|rfl <;> rcases hw with rfl|rfl
  · rw [input₁] at lifted; exact RigidityKernel1010.conflict a lifted
  · rw [input₂] at lifted; exact RigidityKernel1014.conflict a lifted
  · rw [input₃] at lifted; exact RigidityKernel1410.conflict a lifted
  · rw [input₄] at lifted; exact RigidityKernel1414.conflict a lifted

def assignment (w : ℕ) (g : Board) (k : ℕ) := g (k/w) (k%w)

theorem row_major {w j : ℕ} (i : ℕ) (hj : j<w) : (i*w+j)/w=i ∧ (i*w+j)%w=j := by
  have pos : 0<w := by omega
  simp [Nat.add_comm (i*w) j,Nat.add_mul_div_right _ _ pos,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj]

theorem coordinate_eq {h w : ℕ} {g : Board} (rot : Symmetric h w g) {i j : ℕ}
    (hi : i<h) (hj : j<w) : assignment w g (coordinate h w i j)=g i j := by
  by_cases top : i<h/2
  · obtain ⟨x,y⟩ := row_major i hj
    simp [coordinate,top,assignment,x,y]
  · have bound : w-1-j<w := by omega
    obtain ⟨x,y⟩ := row_major (h-1-i) bound
    simpa [coordinate,top,assignment,x,y] using rot i hi j hj

theorem mem_borders {large : Bool} {i j : ℕ} (hr : rim large i j) : (i,j) ∈ borders large := by
  have ⟨hi,hj⟩ := rim_bound hr
  cases large <;> interval_cases i <;> interval_cases j <;> first | decide | simp [rim] at hr

theorem boundary_valid {h w : ℕ} {g : Board} (hh : 10 ≤ h) (hw : 10 ≤ w)
    (rot : Symmetric h w g) (clear : Clear h w g) (flip large : Bool) :
    Satisfies (assignment w g) (boundaryClause h w flip large) := by
  have bnd {j : ℕ} (hj : j<6) : column w flip j<w := column_bound (by omega) _
  by_cases white : g 2 (column w flip 2)=true
  · obtain ⟨i,hi,j,hj,rm,live⟩ := clear flip large white
    refine ⟨(coordinate h w i (column w flip j),true),List.mem_cons_of_mem _ ?_,?_⟩
    · exact List.mem_map.mpr ⟨(i,j),mem_borders rm,rfl⟩
    · exact (coordinate_eq rot (by omega) (bnd hj)).trans live
  · refine ⟨(coordinate h w 2 (column w flip 2),false),List.mem_cons_self,?_⟩
    exact (coordinate_eq rot (by omega) (bnd (by decide : 2<6))).trans (by simpa using white)

theorem projection_matches {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {g : Board}
    (shape : SmallProfiles r s g) (clear : Clear (dim (kept r)) (dim (kept s)) g) :
    ∃ k<32, Same (dim (kept r)) (dim (kept s)) g (grid (dim (kept r)) (dim (kept s)) k) := by
  let h := dim (kept r)
  let w := dim (kept s)
  have par (t : ℕ) (ht : 1 ≤ t) : kept t=1 ∨ kept t=2 := by unfold kept; omega
  have heights : h=10 ∨ h=14 := by rcases par r hr with x|x <;> simp [h,x,dim]
  have widths : w=10 ∨ w=14 := by rcases par s hs with x|x <;> simp [w,x,dim]
  have hh : 10 ≤ h := dim_ten hr
  have hw : 10 ≤ w := dim_ten hs
  have rot : Symmetric h w g := shape.turn
  have convert {i j : ℕ} (hi : i<h) (hj : j<w) := coordinate_eq rot hi hj
  by_contra nowhere
  apply conflict heights widths (assignment w g)
  intro c hc
  obtain ⟨cl,whereIs,rfl⟩ := List.mem_map.mp hc
  apply (encode_iff _ _).mpr
  simp only [List.mem_append] at whereIs
  rcases whereIs with ((row|col)|border)|excluded
  · obtain ⟨i,hi,ci⟩ := List.mem_flatMap.mp row
    obtain ⟨localC,belongs,rfl⟩ := List.mem_map.mp ci
    have rowH : i<h := by have := List.mem_range.mp hi; omega
    obtain ⟨p,readP⟩ := shape.rows i rowH
    exact rename_valid (clauses_of_profile (par s hs) readP belongs)
      (fun l hl => convert rowH (clause_bound widths belongs hl))
  · obtain ⟨j,hj,cj⟩ := List.mem_flatMap.mp col
    obtain ⟨localC,belongs,rfl⟩ := List.mem_map.mp cj
    have colW : j<w := by have := List.mem_range.mp hj; omega
    obtain ⟨p,readP⟩ := shape.cols j colW
    exact rename_valid (clauses_of_profile (par r hr) readP belongs)
      (fun l hl => convert (clause_bound heights belongs hl) colW)
  · simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at border
    rcases border with rfl|rfl|rfl|rfl <;> exact boundary_valid hh hw rot clear _ _
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp excluded
    have k32 := List.mem_range.mp hk
    have exemplar : Symmetric h w (grid h w k) := grid_turn (by unfold kept; omega) (by unfold kept; omega) k32
    have diff : ∃ i<h/2, ∃ j<w, g i j ≠ grid h w k i j := by
      by_contra! agree
      apply nowhere
      refine ⟨k,k32,?_⟩
      intro i hi j hj
      by_cases top : i<h/2
      · exact agree i top j hj
      · have lower : h-1-i<h/2 := by rcases heights with a|a <;> omega
        calc
          _ = g (h-1-i) (w-1-j) := (rot i hi j hj).symm
          _ = _ := agree _ lower _ (by omega)
          _ = grid h w k i j := exemplar i hi j hj
    obtain ⟨i,hi,j,hj,different⟩ := diff
    refine ⟨(i*w+j,!(grid h w k i j)),List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩,?_⟩
    obtain ⟨x,y⟩ := row_major i hj
    change g ((i*w+j)/w) ((i*w+j)%w)=_
    rw [x,y]
    cases a : g i j <;> cases b : grid h w k i j <;> simp_all

end RigidityFinite
