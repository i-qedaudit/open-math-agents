import Counting

/-!
# Density and the size of record-setting numbers

The density estimate has an integer formulation. In a range below
`10^L`, at most a proportion `10^(-R)` can be easy when the digit saving
exceeds the length of the code for the cuts by `R`.
-/

namespace DecimalCollapse

open OMA.S_oeis_a293929 Counting

theorem few_easy {m L t R : ℕ} (hm : m ≤ t) (hL : L ≤ 2^(t+1))
    (hgap : t*(t+2)+1+R ≤ L/2^m) :
    (easy m L).card * 10^R ≤ 10^L := by
  have ht : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have hsize : L+m+1 ≤ 3*2^t := by rw [pow_succ] at hL; omega
  have hm' : m+1 ≤ 2^t := by omega
  have hK : 20*(L+m+1)*(m+1) ≤ 10^(t+2) := by
    calc 20*(L+m+1)*(m+1) ≤ 20*(3*2^t)*2^t :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 hsize) hm'
      _ = 60*4^t := by rw [show (4:ℕ)=2*2 by decide, mul_pow]; ring
      _ ≤ 100*10^t := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [pow_add]; ring
  have hbase : (20*(L+m+1)*(m+1))^m ≤ 10^(t*(t+2)) := by
    calc (20*(L+m+1)*(m+1))^m ≤ (10^(t+2))^m := Nat.pow_le_pow_left hK _
      _ = 10^(m*(t+2)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hm)
  have hfloor := Nat.div_le_self L (2^m)
  calc (easy m L).card * 10^R ≤
          (10*(20*(L+m+1)*(m+1))^m*10^(L-L/2^m))*10^R :=
        Nat.mul_le_mul_right _ (easy_card m L)
    _ ≤ (10*10^(t*(t+2))*10^(L-L/2^m))*10^R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbase))
    _ = 10^(1+t*(t+2)+(L-L/2^m)+R) := by simp only [pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem record_lower (t : ℕ) : 10^(2^t+2) ≤ a (t+5) := by
  by_contra! h
  exact least_hard (t+5) (t+4) (by omega) (balanced t _ h)

private theorem quadratic_bound (m : ℕ) : (2*m+10)^2 ≤ 2^(m+9) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have he : m+1+9 = (m+9)+1 := by omega
    rw [he, pow_succ 2 (m+9)]
    nlinarith [Nat.zero_le (m*m)]

/-- An unconditional upper bound on every record, using the counting theorem. -/
theorem record_upper (m : ℕ) : a (m+1) < 10^(2^m*(2*m+10)^2) := by
  classical
  let L := 2^m*(2*m+10)^2
  let t := 2*m+8
  have hL : L ≤ 2^(t+1) := by
    have he : t+1 = m+(m+9) := by dsimp [t]; omega
    rw [he, pow_add]
    exact Nat.mul_le_mul_left _ (quadratic_bound _)
  have hp : 0 < 2^m := by positivity
  have hd : L/2^m = (2*m+10)^2 := Nat.mul_div_cancel_left _ hp
  have hgap : t*(t+2)+1+1 ≤ L/2^m := by rw [hd]; dsimp [t]; nlinarith
  have hf := few_easy (m := m) (by dsimp [t]; omega) hL hgap
  have hsmall : (easy m L).card < (Finset.range (10^L)).card := by
    simp only [Finset.card_range]
    have hpos : 0 < 10^L := by positivity
    norm_num only [pow_one] at hf
    omega
  obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hhard : ¬ CollapsesWith x m := by
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hx,h⟩)
  have hax : a (m+1) ≤ x :=
    Nat.sInf_le (s := {x : ℕ | ∀ j < m+1, ¬ CollapsesWith x j})
      (fun j hj h => hhard (budget_mono h (by omega)))
  exact hax.trans_lt (Finset.mem_range.mp hx)

end DecimalCollapse
