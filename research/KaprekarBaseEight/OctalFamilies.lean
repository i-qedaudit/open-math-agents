import OctalHistogram

/-! All forty-four transitions of the eight single-parameter catalogue cycles.
Each input line has a constant term and two integer slopes. -/
namespace OctalFamilies
open OctalHistogram

def shiftLine (n : ℕ) (fixed : Bool) (a : Form) : Form :=
  ⟨a.b+n*a.x,if fixed then 0 else a.x,a.y⟩

theorem shift_values (n : ℕ) (h : List Form) (r s : ℤ) :
    atPoint (h.map (shiftLine n false)) r s=atPoint h (n+r) s := by
  simp [atPoint,List.map_map,Function.comp_def,shiftLine,Form.val]
  intro a _
  ring

theorem fixed_values (n : ℕ) (h : List Form) (r s : ℤ) :
    atPoint (h.map (shiftLine n true)) r s=atPoint h n s := by
  simp [atPoint,List.map_map,Function.comp_def,shiftLine,Form.val]
  intro a _
  ring

def rayCheck (h g : List Form) (n : ℕ) : Bool :=
  check (h.map (shiftLine n false)) (g.map (shiftLine n false)) &&
  (List.range n).all (fun i => check (h.map (shiftLine i true)) (g.map (shiftLine i true)))

theorem ray_correct (h g : List Form) (n t : ℕ) (ok : rayCheck h g n=true) :
    advance (atPoint h t 0)=atPoint g t 0 := by
  obtain ⟨tail,small⟩ := Bool.and_eq_true_iff.mp ok
  by_cases lt : t<n
  · have yes := List.all_eq_true.mp small t (List.mem_range.mpr lt)
    simpa only [fixed_values] using checked_step _ _ 0 0 (by decide) (by decide) yes
  · have eq : (n:ℤ)+(t-n:ℕ)=(t:ℤ) := by omega
    simpa only [shift_values,eq] using checked_step _ _ (t-n:ℕ) 0 (by positivity) (by decide) tail

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ray1 : List (List Form) := [
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩],
  [⟨0,0,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨0,1,0⟩,⟨2,1,0⟩]]
theorem ray1_step0 (t : ℕ) : advance (atPoint (ray1[0]!) t 0) = atPoint (ray1[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray1_step1 (t : ℕ) : advance (atPoint (ray1[1]!) t 0) = atPoint (ray1[0]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)

def ray2 : List (List Form) := [
  [⟨1,0,0⟩,⟨0,0,0⟩,⟨4,2,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨3,2,0⟩,⟨2,0,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨1,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨3,1,0⟩]]
theorem ray2_step0 (t : ℕ) : advance (atPoint (ray2[0]!) t 0) = atPoint (ray2[1]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray2_step1 (t : ℕ) : advance (atPoint (ray2[1]!) t 0) = atPoint (ray2[0]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)

def ray3 : List (List Form) := [
  [⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,0⟩],
  [⟨0,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨0,0,0⟩],
  [⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]]
theorem ray3_step0 (t : ℕ) : advance (atPoint (ray3[0]!) t 0) = atPoint (ray3[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray3_step1 (t : ℕ) : advance (atPoint (ray3[1]!) t 0) = atPoint (ray3[2]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray3_step2 (t : ℕ) : advance (atPoint (ray3[2]!) t 0) = atPoint (ray3[0]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)

def ray4 : List (List Form) := [
  [⟨1,0,0⟩,⟨0,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩]]
theorem ray4_step0 (t : ℕ) : advance (atPoint (ray4[0]!) t 0) = atPoint (ray4[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray4_step1 (t : ℕ) : advance (atPoint (ray4[1]!) t 0) = atPoint (ray4[2]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray4_step2 (t : ℕ) : advance (atPoint (ray4[2]!) t 0) = atPoint (ray4[3]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray4_step3 (t : ℕ) : advance (atPoint (ray4[3]!) t 0) = atPoint (ray4[4]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray4_step4 (t : ℕ) : advance (atPoint (ray4[4]!) t 0) = atPoint (ray4[0]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)

def ray5 : List (List Form) := [
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨4,1,0⟩,⟨1,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩]]
theorem ray5_step0 (t : ℕ) : advance (atPoint (ray5[0]!) t 0) = atPoint (ray5[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray5_step1 (t : ℕ) : advance (atPoint (ray5[1]!) t 0) = atPoint (ray5[2]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray5_step2 (t : ℕ) : advance (atPoint (ray5[2]!) t 0) = atPoint (ray5[3]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray5_step3 (t : ℕ) : advance (atPoint (ray5[3]!) t 0) = atPoint (ray5[4]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray5_step4 (t : ℕ) : advance (atPoint (ray5[4]!) t 0) = atPoint (ray5[0]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)

def ray6 : List (List Form) := [
  [⟨1,0,0⟩,⟨0,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩],
  [⟨0,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩]]
theorem ray6_step0 (t : ℕ) : advance (atPoint (ray6[0]!) t 0) = atPoint (ray6[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray6_step1 (t : ℕ) : advance (atPoint (ray6[1]!) t 0) = atPoint (ray6[2]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray6_step2 (t : ℕ) : advance (atPoint (ray6[2]!) t 0) = atPoint (ray6[3]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray6_step3 (t : ℕ) : advance (atPoint (ray6[3]!) t 0) = atPoint (ray6[4]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray6_step4 (t : ℕ) : advance (atPoint (ray6[4]!) t 0) = atPoint (ray6[5]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray6_step5 (t : ℕ) : advance (atPoint (ray6[5]!) t 0) = atPoint (ray6[0]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)

def ray7 : List (List Form) := [
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨4,1,0⟩,⟨1,1,0⟩],
  [⟨0,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨0,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩],
  [⟨0,0,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨0,1,0⟩,⟨2,1,0⟩]]
theorem ray7_step0 (t : ℕ) : advance (atPoint (ray7[0]!) t 0) = atPoint (ray7[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray7_step1 (t : ℕ) : advance (atPoint (ray7[1]!) t 0) = atPoint (ray7[2]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray7_step2 (t : ℕ) : advance (atPoint (ray7[2]!) t 0) = atPoint (ray7[3]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray7_step3 (t : ℕ) : advance (atPoint (ray7[3]!) t 0) = atPoint (ray7[4]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray7_step4 (t : ℕ) : advance (atPoint (ray7[4]!) t 0) = atPoint (ray7[5]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray7_step5 (t : ℕ) : advance (atPoint (ray7[5]!) t 0) = atPoint (ray7[6]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray7_step6 (t : ℕ) : advance (atPoint (ray7[6]!) t 0) = atPoint (ray7[7]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray7_step7 (t : ℕ) : advance (atPoint (ray7[7]!) t 0) = atPoint (ray7[8]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray7_step8 (t : ℕ) : advance (atPoint (ray7[8]!) t 0) = atPoint (ray7[0]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)

def ray8 : List (List Form) := [
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨4,1,0⟩,⟨1,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩],
  [⟨1,0,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨2,1,0⟩],
  [⟨0,0,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨2,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩],
  [⟨1,0,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩,⟨4,1,0⟩,⟨1,1,0⟩],
  [⟨0,0,0⟩,⟨2,1,0⟩,⟨2,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨3,1,0⟩,⟨0,1,0⟩,⟨2,1,0⟩]]
theorem ray8_step0 (t : ℕ) : advance (atPoint (ray8[0]!) t 0) = atPoint (ray8[1]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray8_step1 (t : ℕ) : advance (atPoint (ray8[1]!) t 0) = atPoint (ray8[2]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray8_step2 (t : ℕ) : advance (atPoint (ray8[2]!) t 0) = atPoint (ray8[3]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray8_step3 (t : ℕ) : advance (atPoint (ray8[3]!) t 0) = atPoint (ray8[4]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray8_step4 (t : ℕ) : advance (atPoint (ray8[4]!) t 0) = atPoint (ray8[5]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray8_step5 (t : ℕ) : advance (atPoint (ray8[5]!) t 0) = atPoint (ray8[6]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray8_step6 (t : ℕ) : advance (atPoint (ray8[6]!) t 0) = atPoint (ray8[7]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray8_step7 (t : ℕ) : advance (atPoint (ray8[7]!) t 0) = atPoint (ray8[8]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray8_step8 (t : ℕ) : advance (atPoint (ray8[8]!) t 0) = atPoint (ray8[9]!) t 0 :=
  ray_correct _ _ 0 t (by decide +kernel)
theorem ray8_step9 (t : ℕ) : advance (atPoint (ray8[9]!) t 0) = atPoint (ray8[10]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray8_step10 (t : ℕ) : advance (atPoint (ray8[10]!) t 0) = atPoint (ray8[11]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)
theorem ray8_step11 (t : ℕ) : advance (atPoint (ray8[11]!) t 0) = atPoint (ray8[0]!) t 0 :=
  ray_correct _ _ 1 t (by decide +kernel)

def driftStart : List Form := [⟨2,0,0⟩,⟨1,1,0⟩,⟨6,1,2⟩,⟨4,1,1⟩,⟨4,1,1⟩,⟨6,1,2⟩,⟨1,1,0⟩,⟨5,1,1⟩]
def driftNext : List Form := [⟨2,0,0⟩,⟨2,1,0⟩,⟨5,1,2⟩,⟨4,1,1⟩,⟨4,1,1⟩,⟨5,1,2⟩,⟨2,1,0⟩,⟨5,1,1⟩]
/-- With j=r+1 and z=r+s+5, one subtraction replaces j by j+1 and keeps z unchanged. -/
theorem arbitrarily_long_drift (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    advance (atPoint driftStart r s) = atPoint driftNext r s :=
  checked_step _ _ _ _ hr hs (by decide +kernel)

end OctalFamilies
