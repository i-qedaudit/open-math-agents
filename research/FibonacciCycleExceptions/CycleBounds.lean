import CycleRealBounds
import CycleDenominators
import CycleFinite

namespace CycleExceptions

def Narrow (v : Vector2) := 0 < v.1 ∧ 0 ≤ v.2 ∧ v.2 ≤ 4*v.1

theorem outer_step {e : ℚ} (he : 8 < e) (c : ℕ) {v : Vector2} (h : Narrow v) :
    Narrow (negV ((step e c).act v)) ∧ v.1 < (negV ((step e c).act v)).1 := by
  obtain ⟨hx, hy, hy'⟩ := h
  have large := mul_lt_mul_of_pos_right he hx
  by_cases hc : c = 0 <;> unfold Narrow <;>
    dsimp only [negV, Matrix2.act, step] <;> simp only [hc, if_true, if_false, one_mul, one_div] <;>
    constructor
  all_goals first | (refine ⟨?_,?_,?_⟩ <;> nlinarith) | nlinarith

theorem outer_growth {e : ℚ} (he : 8 < e) (w : List ℕ) (v : Vector2) (hv : Narrow v) :
    v.1 ≤ |((tour e w).act v).1| ∧ (w ≠ [] → v.1 < |((tour e w).act v).1|) := by
  induction w generalizing v with
  | nil => simp [tour, abs_of_pos hv.1]
  | cons c w ih =>
    have grow := outer_step he c hv
    have tail := (ih _ grow.1).1
    rw [act_negV] at tail
    simp only [negV, abs_neg] at tail
    rw [tour, Matrix2.act_mul]
    exact ⟨grow.2.le.trans tail, fun _ => grow.2.trans_le tail⟩

theorem exclude_above {e : ℚ} (he : 8 < e) {w : List ℕ} (hw : w ≠ []) : tour e w ≠ Matrix2.unit := by
  intro h
  have bad := (outer_growth he w initial (by norm_num [Narrow, initial])).2 hw
  norm_num [h, initial] at bad

theorem integer_loops (n : ℕ) (hn : 3 ≤ n) (z : ℤ) :
    tour (z:ℚ) (fibPrefix n) = Matrix2.unit ↔
      (z = 1 ∧ n∈[20, 33, 53, 106]) ∨ (z = 2 ∧ n = 32) := by
  have hw : fibPrefix n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [length_prefix, List.length_nil] at this
    omega
  by_cases hz : z ≤ 0
  · have off := exclude_nonpos (e:=(z:ℚ)) (by exact_mod_cast hz) hw
    simp [off, show z ≠ 1 by omega, show z ≠ 2 by omega]
  by_cases hz' : 8 < z
  · have off := exclude_above (e:=(z:ℚ)) (by exact_mod_cast hz') hw
    simp [off, show z ≠ 1 by omega, show z ≠ 2 by omega]
  have wrap : ∀ j : Fin 8, z = (j.val:ℤ)+1 →
      (tour (z:ℚ) (fibPrefix n) = Matrix2.unit ↔ hits (j.val+1) n) := by
    intro j hj
    have he : (z:ℚ) = ((j.val+1:ℕ):ℚ) := by exact_mod_cast hj
    by_cases hN : n ≤ 267
    · rw [he]; exact finite_hits j n hn hN
    have high : 267 ≤ n := by omega
    have miss : ¬hits (j.val+1) n := by simp [hits, List.mem_cons]; omega
    rw [he, iff_false_intro miss, iff_false]
    by_cases h0 : j.val = 0
    · simpa [h0] using exclude_one (n:=n) (by omega)
    · let k : Fin 7 := ⟨j.val-1, by have := j.isLt; omega⟩
      have hval : (k.val:ℚ)+2 = ((j.val+1:ℕ):ℚ) := by
        have : k.val+2 = j.val+1 := by dsimp [k]; omega
        exact_mod_cast this
      simpa only [hval] using exclude_integer_energy k high
  let j : Fin 8 := ⟨z.toNat-1, by omega⟩
  have hj : z = (j.val:ℤ)+1 := by dsimp [j]; omega
  rw [wrap j hj]
  simp only [hits]
  have h₁ : j.val+1 = 1 ↔ z = 1 := by omega
  have h₂ : j.val+1 = 2 ↔ z = 2 := by omega
  rw [h₁, h₂]

end CycleExceptions
