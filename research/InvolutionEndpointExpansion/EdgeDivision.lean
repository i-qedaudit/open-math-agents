import Mathlib

/-! Triangular change of coordinate and exact degrees of the universal endpoint polynomials. -/
namespace EdgeDivision
open Finset
open scoped Polynomial
noncomputable section

abbrev Series := PowerSeries ℚ
abbrev Poly := Polynomial ℚ

structure Data where
  g0 : Series
  g1 : Series
  h0 : Series
  h1 : Series
  unit : Series
  g00 : g0.coeff 0=0
  g10 : g1.coeff 0=2
  h00 : h0.coeff 0=2
  h10 : h1.coeff 0=0
  h11 : h1.coeff 1= -1/6
  start : unit.coeff 0=1/8

def affine (a b : ℚ) : Poly := Polynomial.C a+Polynomial.C b*Polynomial.X
def target (D : Data) (n : ℕ) := affine (D.g0.coeff n) (D.g1.coeff n)
def coord (D : Data) : Series := PowerSeries.X*D.unit
def weight (D : Data) (p : Series) (n j : ℕ) := (p*coord D^j).coeff n
def kernel (D : Data) (n j : ℕ) := affine (weight D D.h0 n j) (weight D D.h1 n j)

theorem convolution (p q : Series) (n : ℕ) :
    (p*q).coeff n=∑ k∈range (n+1),p.coeff k*q.coeff (n-k) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem weight_value (D : Data) (p : Series) (n j : ℕ) :
    weight D p n j=if j ≤ n then (p*D.unit^j).coeff (n-j) else 0 := by
  rw [weight,coord,mul_pow,mul_left_comm,PowerSeries.coeff_X_pow_mul']

theorem weight_diag (D : Data) (p : Series) (j : ℕ) :
    weight D p j j=p.coeff 0*(1/8)^j := by
  rw [weight_value,if_pos le_rfl,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply,D.start]

theorem kernel_diag (D : Data) (j : ℕ) : kernel D j j=Polynomial.C (2*(1/8)^j) := by
  simp [kernel,weight_diag,D.h00,D.h10,affine]

theorem next_slope (D : Data) (j : ℕ) : weight D D.h1 (j+1) j= -(1/6)*(1/8)^j := by
  rw [weight_value,if_pos (by omega),Nat.add_sub_cancel_left,convolution]
  simp [sum_range_succ,D.h10,D.h11,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,← D.start]
  ring

def answer (D : Data) (n : ℕ) : Poly :=
  Polynomial.C (8^n/2)*(target D n-∑ j∈range n,
    if _h : j<n then kernel D n j*answer D j else 0)
termination_by n

theorem recurrence (D : Data) (n : ℕ) : answer D n=Polynomial.C (8^n/2)*
    (target D n-∑ j∈range n,kernel D n j*answer D j) := by
  rw [answer]
  congr 2
  apply sum_congr rfl
  intro j h
  rw [dif_pos (mem_range.mp h)]

theorem first (D : Data) : answer D 0=Polynomial.X := by
  rw [recurrence]
  norm_num [target,affine,D.g00,D.g10]
  rw [← mul_assoc,← map_mul]
  norm_num

theorem balance (D : Data) (n : ℕ) :
    ∑ j∈range (n+1),kernel D n j*answer D j=target D n := by
  rw [sum_range_succ,kernel_diag,recurrence D n,← mul_assoc,← map_mul]
  have c : (2*(1/8:ℚ)^n)*(8^n/2)=1 := by rw [one_div,inv_pow]; field_simp
  rw [c,map_one,one_mul]
  ring

theorem affine_bound (a b : ℚ) : (affine a b).natDegree ≤ 1 := by
  unfold affine
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X)

theorem affine_product (a b : ℚ) (p : Poly) (n : ℕ) :
    (affine a b*p).coeff (n+1)=a*p.coeff (n+1)+b*p.coeff n := by
  rw [affine,add_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]

theorem shape (D : Data) (n : ℕ) : (answer D n).natDegree=n+1 ∧ (answer D n).coeff (n+1)=(2/3)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [first]
    | succ m =>
      let a : ℚ := 8^(m+1)/2
      let s := ∑ j∈range (m+1),kernel D (m+1) j*answer D j
      have maxTerm (j : ℕ) (hj : j< m+1) : (kernel D (m+1) j*answer D j).natDegree ≤ j+2 := by
        have lo := (ih j hj).1
        exact Polynomial.natDegree_mul_le.trans (by have b := affine_bound (weight D D.h0 (m+1) j) (weight D D.h1 (m+1) j); change (kernel D (m+1) j).natDegree ≤ 1 at b; omega)
      have ds : s.natDegree ≤ m+2 := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        dsimp only [s]
        rw [Polynomial.finsetSum_coeff]
        apply sum_eq_zero
        intro j hj
        have q := mem_range.mp hj
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have w := maxTerm j q
        omega
      have dTarget : (target D (m+1)).natDegree ≤ 1 := affine_bound _ _
      have deg : (answer D (m+1)).natDegree ≤ m+2 := by
        rw [recurrence]
        apply (Polynomial.natDegree_C_mul_le _ _).trans
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ds)
      have topSum : s.coeff (m+2)=-(1/6)*(1/8)^m*(2/3)^m := by
        dsimp only [s]
        rw [sum_range_succ,Polynomial.coeff_add,Polynomial.finsetSum_coeff]
        have lower : (∑ j∈range m,(kernel D (m+1) j*answer D j).coeff (m+2))=0 := by
          apply sum_eq_zero
          intro j hj
          have le := mem_range.mp hj
          have w := maxTerm j (by omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [lower,zero_add,kernel,affine_product,next_slope,(ih m (by omega)).2,
          Polynomial.coeff_eq_zero_of_natDegree_lt (show (answer D m).natDegree < m+2 by rw [(ih m (by omega)).1]; omega)]
        ring
      have top : (answer D (m+1)).coeff (m+2)=(2/3)^(m+1) := by
        rw [recurrence,Polynomial.coeff_C_mul,Polynomial.coeff_sub,
          Polynomial.coeff_eq_zero_of_natDegree_lt (show (target D (m+1)).natDegree< m+2 by omega)]
        change a*(0-s.coeff (m+2)) = _
        rw [topSum]
        have cancel : (8:ℚ)^m*(1/8)^m=1 := by rw [← mul_pow]; norm_num
        dsimp [a]
        rw [pow_succ,pow_succ (2/3:ℚ)]
        linear_combination (2/3:ℚ)^m*(2/3)*cancel
      exact ⟨Polynomial.natDegree_eq_of_le_of_coeff_ne_zero deg (top ▸ pow_ne_zero _ (by norm_num)),top⟩

end
end EdgeDivision
