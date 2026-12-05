import DiceFirstOrder
import DiceCarries

namespace DiceValuation

open Polynomial FFL_A402341

/-- Centre after adding enough linear factors to reach total degree 2D. -/
noncomputable def middle (D E : ℕ) (T : ℤ[X]) : ℤ := (base (D-E)*T).coeff D

@[simp] theorem middle_zero (D E : ℕ) : middle D E 0 = 0 := by simp [middle]

@[simp] theorem middle_add (D E : ℕ) (P Q : ℤ[X]) :
    middle D E (P+Q) = middle D E P + middle D E Q := by simp [middle,mul_add]

@[simp] theorem middle_smul (c : ℤ) (D E : ℕ) (P : ℤ[X]) :
    middle D E (c • P) = c * middle D E P := by
  unfold middle
  rw [mul_smul_comm,coeff_smul,smul_eq_mul]

theorem middle_shift {D E F : ℕ} (h : E+F ≤ D) (T : ℤ[X]) :
    middle D (E+F) (base E*T) = middle D F T := by
  unfold middle
  rw [←mul_assoc,←base_add,show D-(E+F)+E=D-F by omega]

theorem middle_gen {D E j : ℕ} (hE : E ≤ D) (hj : j ≤ E) :
    middle D E (gen E j) = (2:ℤ)^(s j+1) * ((2*(D-j)).choose (D-j) : ℤ) := by
  have g : base (D-E)*gen E j = gen D j := by
    unfold base gen
    rw [show 2*(D-j) = 2*(D-E)+2*(E-j) by omega,pow_add]
    ring
  rw [middle,g,coeff_gen D j (by omega)]

theorem low_gen {k h E j : ℕ} (hh : 0 < h) (hE : E ≤ 2^k*h)
    (hj : 0 < j) (hjE : j ≤ E) (hl : j < 2^k) :
    let D := 2^k*h
    (2:ℤ)^(s D+2) ∣ middle D E (gen E j) := by
  dsimp only
  rw [middle_gen hE hjE]
  have strict := strict_low_carry k h j hh hj hl
  have div : (2:ℤ)^(s (2^k*h)+2) ∣ 2^(s j+1)*2^(s (2^k*h-j)) := by
    rw [←pow_add]
    exact pow_dvd_pow _ (by omega)
  exact div.trans (mul_dvd_mul_left _ (dvd_central _))

theorem middle_low {k h E : ℕ} (hh : 0 < h) (hE : E < 2^k) {T : ℤ[X]} (ht : T ∈ Tail E) :
    (2:ℤ)^(s (2^k*h)+2) ∣ middle (2^k*h) E T := by
  have hm : 2^k ≤ 2^k*h := Nat.le_mul_of_pos_right _ hh
  induction ht using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨j,hj,hjE,rfl⟩ := hp
    exact low_gen hh (by omega) hj hjE (by omega)
  | zero => simp
  | add p q _ _ a b => rw [middle_add]; exact dvd_add a b
  | smul c p _ a => rw [middle_smul]; exact dvd_mul_of_dvd_right a c

private theorem eval_before {E j : ℕ} (h : j < E) : (gen E j).eval (-1) = 0 := by
  obtain ⟨v,eqn⟩ : ∃ v, 2*(E-j)=v+1 := ⟨2*(E-j)-1,by omega⟩
  simp [gen,eqn]

private theorem eval_at_end (E : ℕ) (he : Even E) :
    (gen E E).eval (-1) = (2:ℤ)^(s E+1) := by simp [gen,he.neg_one_pow]

theorem middle_top {k h : ℕ} (hh : 0 < h) (even : Even (2^k)) {T : ℤ[X]} (ht : T ∈ Tail (2^k)) :
    let D := 2^k*h
    (2:ℤ)^(s D+2) ∣ middle D (2^k) T -
      T.eval (-1) * ((2*(D-2^k)).choose (D-2^k) : ℤ) := by
  dsimp only
  have hm : 2^k ≤ 2^k*h := Nat.le_mul_of_pos_right _ hh
  induction ht using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j,hj,hjE,rfl⟩ := hp
    rcases Nat.lt_or_eq_of_le hjE with lo|rfl
    · rw [eval_before lo,zero_mul,sub_zero]
      exact low_gen hh hm hj hjE lo
    · rw [eval_at_end _ even,middle_gen hm le_rfl,sub_self]
      exact dvd_zero _
  | zero => simp
  | add p q _ _ a b =>
    rw [middle_add,eval_add,add_mul,show ∀ x y z w : ℤ, x+y-(z+w)=(x-z)+(y-w) by intros; ring]
    exact dvd_add a b
  | smul c p _ a =>
    rw [middle_smul,eval_smul,smul_eq_mul,mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right a c

theorem middle_product {D E F : ℕ} (hle : E+F ≤ D)
    {T U : ℤ[X]} (ht : T ∈ Tail E) (hu : U ∈ Tail F) :
    (2:ℤ)^(s D+2) ∣ middle D (E+F) (T*U) := by
  obtain ⟨V,hV,eq⟩ := tail_pair ht hu
  rw [eq,←smul_eq_C_mul,middle_smul]
  have div := tail_coeff (base_shift hle hV)
  change (2:ℤ)^(s D+1) ∣ middle D (E+F) V at div
  rw [show s D+2=(s D+1)+1 by omega,pow_succ']
  exact mul_dvd_mul_left 2 div

end DiceValuation
