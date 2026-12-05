import Mathlib

namespace Wronskian

def pinSign (p k : ℕ) : ℤ := (-1)^((k+1).choose 2+k*p)

theorem twice_triangle (k : ℕ) : 2*((k+1).choose 2)=k*(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith only [ih]

theorem sign_complement (p r k : ℕ) (h : r+k+1=2*p) : pinSign p r = pinSign p k := by
  have h1 := congrArg (fun z : ℕ => r*z) h
  have h2 := congrArg (fun z : ℕ => k*z) h
  have ex : (r+1).choose 2+r*p+2*p*k=(k+1).choose 2+k*p+2*p*r := by
    nlinarith only [twice_triangle r, twice_triangle k, h1, h2]
  have cancel (a b : ℕ) : (-1:ℤ)^(2*a*b)=1 := by rw [pow_mul, pow_mul]; norm_num
  have he := congrArg (fun z : ℕ => (-1:ℤ)^z) ex
  simpa only [pow_add, cancel, mul_one, pinSign] using he

theorem pinSign_four_steps (p k : ℕ) : pinSign p (k+4)=pinSign p k := by
  have he : (k+4+1).choose 2+(k+4)*p=(k+1).choose 2+k*p+2*(2*p+2*k+5) := by
    nlinarith only [twice_triangle k, twice_triangle (k+4)]
  unfold pinSign
  rw [he, pow_add, pow_mul]
  norm_num

theorem pinSign_two_orders (p k : ℕ) : pinSign (p+2) k=pinSign p k := by
  unfold pinSign
  rw [show (k+1).choose 2+k*(p+2)=(k+1).choose 2+k*p+2*k by ring, pow_add, pow_mul]
  norm_num

end Wronskian
