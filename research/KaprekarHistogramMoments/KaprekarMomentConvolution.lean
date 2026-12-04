import KaprekarMomentBasis

/-! The binomial convolution used when adding another occupied digit class. -/
namespace KaprekarMomentBasis
open Finset
open Finset.HasAntidiagonal

theorem occupancy_convolution (q i n l : ℕ) :
    (∑ z ∈ antidiagonal n, z.1.choose l * (z.2+q).choose (q+i)) =
      (n+q+1).choose (q+i+l+1) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | zero =>
      cases i with
      | zero => simp
      | succ i =>
        simp [Nat.choose_eq_zero_of_lt (show q<q+(i+1) by omega),
              Nat.choose_eq_zero_of_lt (show q+1<q+(i+1)+1 by omega)]
    | succ l =>
      simp [Nat.choose_eq_zero_of_lt (show q+1<q+i+(l+1)+1 by omega)]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    cases l with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, Nat.add_zero]
      have h := ih 0
      simp only [Nat.choose_zero_right,one_mul,Nat.add_zero] at h
      rw [h,show n+1+q=n+q+1 by omega]
      exact (Nat.choose_succ_succ (n+q+1) (q+i)).symm
    | succ l =>
      simp only [Nat.choose_zero_succ,zero_mul,zero_add]
      calc _ = (∑ z ∈ antidiagonal n, z.1.choose l * (z.2+q).choose (q+i)) +
                 ∑ z ∈ antidiagonal n, z.1.choose (l+1) * (z.2+q).choose (q+i) := by
                 rw [← Finset.sum_add_distrib]
                 apply Finset.sum_congr rfl
                 intro z _
                 rw [Nat.choose_succ_succ z.1 l,add_mul]
           _ = _ := by
             rw [ih l,ih (l+1),show n+1+q=n+q+1 by omega,
               show q+i+(l+1)=q+i+l+1 by omega]
             exact (Nat.choose_succ_succ (n+q+1) (q+i+l+1)).symm

end KaprekarMomentBasis
