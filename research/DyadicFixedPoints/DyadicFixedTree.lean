import Mathlib

/-! Propagation of strict deviations along doubling of digit labels. -/
namespace DyadicFixedTree

structure Rules (m c : ℕ) (k : ℕ → ℕ) : Prop where
  central : k m=2*c
  oddLe (i : ℕ) (hi : i < m) : k (2*i+1) ≤ 2*c
  large (i : ℕ) (hi : 0 < i) (lim : i < m) (h : 2*c < k (2*i)) :
    2*c < k i ∨ 2*c < k (i+m)
  equal (i : ℕ) (hi : 0 < i) (lim : i < m) (first : k i ≤ 2*c) (second : k (i+m) ≤ 2*c)
    (h : k (2*i)=2*c) : k i=2*c ∧ k (i+m)=2*c

/-- Every multiplicity above the uniform value is supported on the odd-order subgroup. -/
theorem divisor_of_over {m c : ℕ} {k : ℕ → ℕ} (rule : Rules m c k) (r : ℕ)
    (div : 2^r ∣ 2*m) {j : ℕ} (pos : 0 < j) (bound : j < 2*m) (big : 2*c < k j) : 2^r ∣ j := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    have dm : 2^r ∣ m := by
      rw [pow_succ'] at div
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) div
    have even : 2 ∣ j := by
      by_contra h
      have eq : 2*(j/2)+1=j := by omega
      have small := rule.oddLe (j/2) (by omega)
      rwa [eq,show k j ≤ 2*c ↔ False by omega] at small
    obtain ⟨i,rfl⟩ := even
    have factor : 2^r ∣ 2*m := dm.trans (by simp)
    have di : 2^r ∣ i := by
      rcases rule.large i (by omega) (by omega) big with a|b
      · exact ih factor (by omega) (by omega) a
      · have hit := ih factor (by omega) (by omega) b
        exact (Nat.dvd_add_iff_left dm).mpr hit
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 di

theorem uniform (v : ℕ) {c : ℕ} {k : ℕ → ℕ} (rule : Rules (2^v) c k)
    {j : ℕ} (pos : 0 < j) (bound : j < 2*(2^v)) : k j=2*c := by
  let m := 2^v
  have mm : 2^(v+1)=2*m := pow_succ' 2 v
  have cap (x : ℕ) (xp : 0 < x) (xb : x < 2*m) : k x ≤ 2*c := by
    by_contra! large
    have div := divisor_of_over rule (v+1) (by rw [mm]) xp xb large
    have lim := Nat.le_of_dvd xp div
    omega
  by_contra bad
  have seed : k j < 2*c := lt_of_le_of_ne (cap _ pos bound) bad
  have survive (r : ℕ) (hr : r ≤ v+1) : ∃ x : ℕ, 0 < x ∧ x < 2*m ∧ k x < 2*c ∧ 2^r ∣ x := by
    induction r with
    | zero => exact ⟨j,pos,bound,seed,by simp⟩
    | succ r ih =>
      obtain ⟨x,xp,xb,low,div⟩ := ih (by omega)
      have dm : 2^r ∣ m := pow_dvd_pow 2 (by omega : r ≤ v)
      have neq : x≠m := by rintro rfl; exact (ne_of_lt low) rule.central
      let i := if x < m then x else x-m
      have geom : 0 < i ∧ i < m ∧ (x=i ∨ x=i+m) ∧ 2^r ∣ i := by
        by_cases lo : x < m
        · simp [i,lo,xp,div]
        · have d := Nat.dvd_sub div dm
          simp only [i,if_neg lo]
          exact ⟨by omega,by omega,Or.inr (by omega),d⟩
      obtain ⟨ip,ib,which,di⟩ := geom
      have ls := cap i ip (by omega)
      have rs := cap (i+m) (by omega) (by omega)
      have small : k (2*i) < 2*c := by
        have ub := cap (2*i) (by omega) (by omega)
        by_contra! w
        have parents := rule.equal i ip ib ls rs (by omega)
        rcases which with h|h
        · exact low.ne ((congrArg k h).trans parents.1)
        · exact low.ne ((congrArg k h).trans parents.2)
      exact ⟨2*i,by omega,by omega,small,by rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 di⟩
  obtain ⟨x,xp,xb,_,div⟩ := survive (v+1) le_rfl
  have lim := Nat.le_of_dvd xp div
  omega

/-- Inside the subgroup of order a power of two, all interior multiplicities are uniform. -/
theorem subgroup {t c : ℕ} (v : ℕ) (ht : Odd t) {k : ℕ → ℕ}
    (rule : Rules ((2^v)*t) c k) {j : ℕ} (pos : 0 < j) (bound : j < 2*2^v) : k (j*t)=2*c := by
  obtain ⟨q,tq⟩ := ht
  have tp : 0 < t := by omega
  let f := fun i => k (i*t)
  have restricted : Rules (2^v) c f := by
    refine ⟨rule.central,?_,?_,?_⟩
    · intro i hi
      have eq : (2*i+1)*t=2*(i*t+q)+1 := by rw [tq]; ring
      have lt : (2*i+1)*t < (2*(2^v))*t := Nat.mul_lt_mul_of_pos_right (by omega) tp
      have r := rule.oddLe (i*t+q) (by rw [eq] at lt; rw [mul_assoc] at lt; omega)
      simpa only [f,eq] using r
    · intro i hi lim large
      have h := rule.large (i*t) (Nat.mul_pos hi tp) (Nat.mul_lt_mul_of_pos_right lim tp) (by simpa only [f,mul_assoc] using large)
      simpa only [f,add_mul] using h
    · intro i hi lim left right eq
      have h := rule.equal (i*t) (Nat.mul_pos hi tp) (Nat.mul_lt_mul_of_pos_right lim tp) left
        (by simpa only [f,add_mul] using right) (by simpa only [f,mul_assoc] using eq)
      simpa only [f,add_mul] using h
  exact uniform v restricted pos bound

end DyadicFixedTree
