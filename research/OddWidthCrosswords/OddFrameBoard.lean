import OddFrameProfile
import SixWhiteColumns
import SixRowCrosswords

/-! The published six-row clue optimum in this width class saturates every row and column. -/
namespace OddFrameBoard
open OddFrameProfile RigidityProfile SixWhiteColumns SixTotals SixUpper SixRowCrosswords
open Finset FerlandBounds RectGrid WeakLines
open WeakGrid (Board transpose)

structure Local (s : ℕ) (g : Board) : Prop where
  rows : ∀ i<6, ∃ p : Profile s, Describes p (g i)
  cols : ∀ j<width s, test (fun i => g i j)
  seams : ∀ j, j+1<width s → ∃ i<6, g i j=true ∧ g i (j+1)=true
  turn : Symmetric 6 (width s) g

theorem optimum (s : ℕ) : IsGreatest (scores 6 (width s)) (width s+6*(s+1)) := by
  have hb : bonus (width s)=0 := by unfold bonus width; split_ifs <;> omega
  have eq : answer (width s)=width s+6*(s+1) := by
    simp only [answer,hb,Nat.add_zero]
    congr 2
    unfold width
    omega
  exact eq ▸ exact_six_rows (n:=width s) (by unfold width; omega)

theorem characterization {s : ℕ} {g : Board} : Local s g ↔ Rules 6 (width s) g ∧
    IsGreatest (scores 6 (width s)) (clues 6 (width s) g) := by
  have pos : 0<width s := by unfold width; omega
  constructor
  · intro h
    have rows (i : ℕ) (hi : i<6) := row_profile.2 (h.rows i hi)
    have score : clues 6 (width s) g=width s+6*(s+1) := by
      unfold clues rowScore
      rw [sum_congr rfl (fun i hi => (rows i (mem_range.mp hi)).2),
          sum_congr rfl (fun j hj => one (w:=transpose g j) (h.cols j (mem_range.mp hj)))]
      simp [Nat.add_comm]
    exact ⟨⟨⟨fun i hi => (rows i hi).1,fun j hj => ((line_test _).2 (h.cols j hj)).1⟩,
      h.turn,(intersections pos h.cols).2 h.seams⟩,score ▸ optimum s⟩
  · rintro ⟨ok,best⟩
    have score := le_antisymm ((optimum s).2 best.1) (best.2 (optimum s).1)
    have rc (i) (hi : i ∈ range 6) : count (width s) (g i) ≤ s+1 := by
      have c := row_cap ok (mem_range.1 hi)
      have modSize : (width s+1)/4=s+1 := by unfold width; omega
      exact modSize ▸ c
    have vc (j) (hj : j ∈ range (width s)) : count 6 (transpose g j) ≤ 1 := line_bound (t:=1) (ok.three.2 j (mem_range.1 hj))
    have rlimit := sum_le_sum rc
    have vlimit := sum_le_sum vc
    simp only [sum_const,card_range,smul_eq_mul,Nat.mul_one] at rlimit vlimit
    unfold clues rowScore at score
    have fullRow := (sum_eq_sum_iff_of_le rc).1 (by simp only [sum_const,card_range,smul_eq_mul]; omega)
    have fullCol := (sum_eq_sum_iff_of_le vc).1 (by simp only [sum_const,card_range,smul_eq_mul,Nat.mul_one]; omega)
    have cols (j : ℕ) (hj : j<width s) : test (fun i => g i j) := by
      apply (line_test (transpose g j)).1
      obtain ⟨i,hi⟩ : (starts 6 (transpose g j)).Nonempty := card_pos.1 (by change 0<count _ _; rw [fullCol j (mem_range.2 hj)]; decide)
      exact ⟨ok.three.2 j hj,i,(mem_starts.1 hi).1,(mem_starts.1 hi).2.1⟩
    exact ⟨fun i hi => row_profile.1 ⟨ok.three.1 i hi,fullRow i (mem_range.2 hi)⟩,cols,
      (intersections pos cols).1 ok.connected,ok.turn⟩

end OddFrameBoard
