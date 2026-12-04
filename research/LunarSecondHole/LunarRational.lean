import LunarKernels

/-! The coefficient recurrence supplied by each concrete rational generating function. -/
namespace LunarRational
open LunarRenewal LunarKernels LunarLocalLimit LunarTracking Polynomial Finset
noncomputable section

private theorem twiceZ : 2*Z=Polynomial.X := by
  change (2:Poly)*(C (1/2)*Polynomial.X)=_
  rw [← mul_assoc,show (2:Poly)=C (2:ℝ) by exact (map_ofNat Polynomial.C 2).symm,← map_mul]
  norm_num

theorem equation (K : Kind) {d : ℕ} (hd : 0 < d) :
    (1-PowerSeries.X+PowerSeries.C (delta d)*PowerSeries.X^d*(Q K:Series))*row K d=(P K:Series) := by
  have eq : (1-Z)*(1-T K d)=1-Polynomial.X+Z^d*Q K := by simpa only [T,Q,twiceZ] using algebra K Z hd
  have mapped := congrArg (fun a : Poly => (a:Series)) eq
  simp only [Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X,Polynomial.coe_pow] at mapped
  have scale : (Z:Series)^d=PowerSeries.C (delta d)*PowerSeries.X^d := by
    simp only [Z,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,mul_pow,delta,map_pow]
  rw [scale] at mapped
  rw [← mapped,row,P,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one]
  have inv := identity (T K d) (zero_coeff K hd)
  linear_combination (1-(Z:Series))*(J K:Series)*inv

theorem coeff_equation (K : Kind) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (row K d).coeff k - delayed (fun n => (row K d).coeff n) 1 k +
      delta d*(if d ≤ k then (((Q K:Series)*row K d).coeff (k-d)) else 0)=(P K).coeff k := by
  have h := congrArg (fun a : Series => a.coeff k) (equation K hd)
  simp only [add_mul,sub_mul,one_mul,map_add,map_sub,Polynomial.coeff_coe] at h
  rw [show PowerSeries.X*row K d=PowerSeries.X^1*row K d by rw [pow_one],
    show PowerSeries.C (delta d)*PowerSeries.X^d*(Q K:Series)*row K d=
      PowerSeries.C (delta d)*(PowerSeries.X^d*((Q K:Series)*row K d)) by ring,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul'] at h
  exact h

theorem initial (K : Kind) {d : ℕ} (hd : 7 ≤ d) :
    (row K d).coeff 6=(P K).eval 1 := by
  have h (k : ℕ) (hk : k < d) : (row K d).coeff k=∑ i∈range (k+1),(P K).coeff i := by
    induction k with
    | zero =>
      have a := coeff_equation K (by omega : 0 < d) 0
      simpa only [Nat.zero_add,sum_range_one,delayed,if_neg (by omega : ¬1≤0),if_neg (by omega : ¬d≤0),sub_zero,mul_zero,add_zero] using a
    | succ k ih =>
      have a := coeff_equation K (by omega : 0 < d) (k+1)
      rw [if_neg (by omega : ¬d≤k+1),delayed,if_pos (by omega),Nat.add_sub_cancel,mul_zero,add_zero,ih (by omega)] at a
      rw [sum_range_succ]
      linarith
  rw [h 6 (by omega),Polynomial.eval_eq_sum_range' (n:=7) (by have := p_degree K; omega)]
  simp

theorem coefficients (p : Poly) (f : Series) (d k : ℕ) (small : p.natDegree < 6) :
    (if d ≤ k then ((p:Series)*f).coeff (k-d) else 0)=
        ∑ i∈range 6,p.coeff i*delayed (fun n => f.coeff n) (d+i) k := by
  by_cases cap : d ≤ k
  · rw [if_pos cap,coeff_product]
    let s := min (k-d+1) 6
    have a : ∑ i∈range s,p.coeff i*f.coeff (k-d-i)=∑ i∈range (k-d+1),p.coeff i*f.coeff (k-d-i) := by
      apply sum_subset (range_mono (min_le_left _ _))
      intro i hi ni
      have t := mem_range.mp hi
      have w : s ≤ i := Nat.not_lt.mp (fun h => ni (mem_range.mpr h))
      have ge : 6 ≤ i := by dsimp [s] at w; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (small.trans_le ge),zero_mul]
    have b : ∑ i∈range s,p.coeff i*delayed (fun n => f.coeff n) (d+i) k=∑ i∈range 6,p.coeff i*delayed (fun n => f.coeff n) (d+i) k := by
      apply sum_subset (range_mono (min_le_right _ _))
      intro i hi ni
      have t := mem_range.mp hi
      have w : s ≤ i := Nat.not_lt.mp (fun h => ni (mem_range.mpr h))
      have big : k < d+i := by dsimp [s] at w; omega
      simp only [delayed,if_neg (Nat.not_le.mpr big),mul_zero]
    rw [← a,← b]
    apply sum_congr rfl
    intro i hi
    have m := mem_range.mp hi
    have di : d+i ≤ k := by dsimp [s] at m; omega
    simp only [delayed,if_pos di,Nat.sub_add_eq]
  · rw [if_neg cap]
    symm
    apply sum_eq_zero
    intro i _
    simp only [delayed,if_neg (by omega : ¬d+i≤k),mul_zero]

theorem recurrence (K : Kind) {d k : ℕ} (hd : 7 ≤ d) (hk : 6 ≤ k) :
    (row K d).coeff (k+1)-(row K d).coeff k =
    -delta d*∑ i∈range 6,(Q K).coeff i*delayed (fun n => (row K d).coeff n) (d+i) (k+1) := by
  have a := coeff_equation K (by omega : 0 < d) (k+1)
  rw [coefficients _ _ _ _ (q_degree K),delayed,if_pos (by omega),Nat.add_sub_cancel,
    Polynomial.coeff_eq_zero_of_natDegree_lt (show (P K).natDegree < k+1 by have := p_degree K; omega)] at a
  linarith

theorem mass_value (K : Kind) : (∑ i∈range 6,(Q K).coeff i)=(Q K).eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (q_degree K)]
  simp

theorem constants (K : Kind) :
    ((P K).eval 1,(Q K).eval 1)=match K with
    | .full => (1/2,1/8)
    | .first => (1/4,5/16)
    | .singleHead => (1/8,11/32)
    | .doubleHead => (1/8,21/32) := by
  cases K <;> norm_num [P,Q,J,Z,entry,extra]

end
end LunarRational
