import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace LateGrowing

noncomputable section

def evenPeak (n : ℕ) : ℝ := (n.centralBinom : ℝ)/4^n

private theorem peak_step (n : ℕ) :
    (2*(n:ℝ)+2)*evenPeak (n+1) = (2*(n:ℝ)+1)*evenPeak n := by
  have hh : ((n:ℝ)+1)*(n+1).centralBinom = 2*(2*(n:ℝ)+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [evenPeak, evenPeak, pow_succ]
  field_simp
  linarith

theorem even_peak_square (n : ℕ) : (2*(n:ℝ)+1)*(evenPeak n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [evenPeak]
  | succ n ih =>
    let a := 2*(n:ℝ)+1
    let b := 2*(n:ℝ)+2
    let c := 2*(n:ℝ)+3
    have hrec : b*evenPeak (n+1)=a*evenPeak n := peak_step n
    have hab : a*c ≤ b^2 := by dsimp [a,b,c]; nlinarith
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hh : c*(evenPeak (n+1))^2 ≤ 1 := by
      apply le_of_mul_le_mul_right (a := b^2) _ (by positivity)
      calc
        c*(evenPeak (n+1))^2*b^2 = c*(b*evenPeak (n+1))^2 := by ring
        _ = (a*c)*(a*(evenPeak n)^2) := by rw [hrec]; ring
        _ ≤ b^2*1 := mul_le_mul hab ih (mul_nonneg ha (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    push_cast
    dsimp [c] at hh
    linarith

private theorem even_peak_root (n : ℕ) : (n.centralBinom : ℝ)*Real.sqrt (2*(n:ℝ)+1) ≤ 4^n := by
  have hh := even_peak_square n
  have hs : (evenPeak n * Real.sqrt (2*(n:ℝ)+1))^2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact hh
  have hp : evenPeak n * Real.sqrt (2*(n:ℝ)+1) ≤ 1 := by nlinarith
  unfold evenPeak at hp
  rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hp
  exact hp

theorem binomial_peak_bound (j q : ℕ) :
    (j.choose q : ℝ)*Real.sqrt ((j:ℝ)+1) ≤ 2^j := by
  obtain he | ho := Nat.even_or_odd j
  · obtain ⟨r, hr⟩ := he
    have hj : j=2*r := by omega
    clear hr
    subst j
    have hc : ((2*r).choose q : ℝ) ≤ r.centralBinom := by exact_mod_cast Nat.choose_le_centralBinom q r
    have h := (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans (even_peak_root r)
    rw [pow_mul]
    norm_num at h ⊢
    exact h
  · obtain ⟨r,hr⟩ := ho
    have hj : j=2*r+1 := by omega
    clear hr
    subst j
    have hm : (2*r+1)/2=r := by omega
    have hc : ((2*r+1).choose q : ℝ) ≤ (2*r+1).choose r := by
      exact_mod_cast (hm ▸ Nat.choose_le_middle q (2*r+1))
    have hEq : 2*(2*r+1).choose r = (r+1).centralBinom := by
      have hsym := Nat.choose_symm (n := 2*r+1) (k := r) (by omega)
      rw [show 2*r+1-r=r+1 by omega] at hsym
      rw [Nat.centralBinom_eq_two_mul_choose, show 2*(r+1)=(2*r+1)+1 by omega,
        Nat.choose_succ_succ, hsym]
      omega
    have hr' : (2*r+1).choose r * (2:ℝ) = (r+1).centralBinom := by
      exact_mod_cast ((Nat.mul_comm _ _).trans hEq : (2*r+1).choose r*2 = _)
    have hb := even_peak_root (r+1)
    rw [← hr', pow_succ] at hb
    have hs : Real.sqrt (((2*r+1:ℕ):ℝ)+1) ≤ Real.sqrt (2*((r+1:ℕ):ℝ)+1) := by
      apply Real.sqrt_le_sqrt
      push_cast
      linarith
    have hh := mul_le_mul hc hs (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    rw [pow_succ, pow_mul]
    norm_num at hh hb ⊢
    linarith

end

end LateGrowing
