import LunarRenewal
import LunarLocalLimit

/-! The four explicit renewal kernels and a common geometric majorant. -/
namespace LunarKernels
open LunarRenewal LunarLocalLimit Polynomial Finset
open scoped Polynomial
noncomputable section

inductive Kind where | full | first | singleHead | doubleHead deriving DecidableEq

def extra {R : Type*} [CommRing R] (K : Kind) (z : R) : R := match K with
  | .full => 1+z+z^2
  | .first => 1+z^2+z^3
  | .singleHead => z+2*z^2+2*z^3+z^4
  | .doubleHead => 2*z^2+z^3+z^4

def entry {R : Type*} [CommRing R] (K : Kind) (z : R) : R := match K with
  | .full => 1
  | .first => 1-z
  | .singleHead => 1-z-z^2
  | .doubleHead => z*(1-z)

def steps {R : Type*} [CommRing R] (K : Kind) (d : ℕ) (z : R) := z*(∑ i∈range (d-1),z^i)+z^d*extra K z
def Z : Poly := C (1/2)*X
def J (K : Kind) := entry K Z
def P (K : Kind) := (1-Z)*J K
def Q (K : Kind) := 1-(1-Z)*extra K Z
def T (K : Kind) (d : ℕ) := steps K d Z
def row (K : Kind) (d : ℕ) : Series := (J K:Series)*kernel (T K d)

theorem algebra {R : Type*} [CommRing R] (K : Kind) (z : R) {d : ℕ} (hd : 0 < d) :
    (1-z)*(1-steps K d z)=1-2*z+z^d*(1-(1-z)*extra K z) := by
  have s := mul_neg_geom_sum z (d-1)
  have e : z^(d-1)*z=z^d := by rw [← pow_succ,show d-1+1=d by omega]
  unfold steps
  linear_combination -z*s+e

theorem eval_extra (K : Kind) (p : Poly) (x : ℝ) :
    (extra K p).eval x = extra K (p.eval x) := by cases K <;> simp [extra]
theorem eval_entry (K : Kind) (p : Poly) (x : ℝ) :
    (entry K p).eval x = entry K (p.eval x) := by cases K <;> simp [entry]
theorem eval_steps (K : Kind) (d : ℕ) (p : Poly) (x : ℝ) :
    (steps K d p).eval x = steps K d (p.eval x) := by simp [steps,eval_extra,Polynomial.eval_finsetSum]
theorem zval (x : ℝ) : Z.eval x=(1/2)*x := by simp [Z]
theorem zero_coeff (K : Kind) {d : ℕ} (hd : 0 < d) : (T K d).coeff 0=0 := by
  rw [coeff_zero_eq_eval_zero,T,eval_steps,zval]
  simp [steps,zero_pow hd.ne']

def Positive (p : Poly) := ∀ i,0 ≤ p.coeff i
private theorem p_add {p q : Poly} (hp : Positive p) (hq : Positive q) : Positive (p+q) :=
  fun i => (coeff_add p q i).symm ▸ add_nonneg (hp i) (hq i)
private theorem p_mul {p q : Poly} (hp : Positive p) (hq : Positive q) : Positive (p*q) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg (fun i _ => mul_nonneg (hp i.1) (hq i.2))
private theorem p_one : Positive 1 := by intro i; simp [coeff_one]; split <;> norm_num
private theorem p_two : Positive 2 := by simpa only [one_add_one_eq_two] using p_add p_one p_one
private theorem p_pow {p : Poly} (h : Positive p) (i : ℕ) : Positive (p^i) := by
  induction i with
  | zero => simpa using p_one
  | succ i ih => simpa only [pow_succ] using p_mul ih h
theorem positive_coeff (K : Kind) (d : ℕ) : Positive (T K d) := by
  have hz : Positive Z := by intro i; simp [Z,coeff_C_mul,coeff_X]; split <;> norm_num
  have ht : Positive (∑ i∈range (d-1),Z^i) := by
    intro n
    rw [Polynomial.finsetSum_coeff]
    exact sum_nonneg (fun i _ => p_pow hz i n)
  have he : Positive (extra K Z) := by
    cases K with
    | full => exact p_add (p_add p_one hz) (p_pow hz 2)
    | first => exact p_add (p_add p_one (p_pow hz 2)) (p_pow hz 3)
    | singleHead => exact p_add (p_add (p_add hz (p_mul p_two (p_pow hz 2))) (p_mul p_two (p_pow hz 3))) (p_pow hz 4)
    | doubleHead => exact p_add (p_add (p_mul p_two (p_pow hz 2)) (p_pow hz 3)) (p_pow hz 4)
  exact p_add (p_mul hz ht) (p_mul (p_pow hz d) he)

theorem low_value (K : Kind) {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 51/100) :
    1/8 ≤ 1-(1-x)*extra K x := by
  have x0 : 0 ≤ x := by linarith
  have u := pow_le_pow_left₀ x0 hi 2
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) lo 3
  have x4 := pow_nonneg x0 4
  have x5 := pow_nonneg x0 5
  cases K <;> simp only [extra] <;> nlinarith

def ratio (d : ℕ) := 1-delta d/16

theorem tilted (K : Kind) {d : ℕ} (hd : 7 ≤ d) :
    0 < ratio d ∧ (ratio d)⁻¹ ≤ 2 ∧ (T K d).eval (ratio d)⁻¹ ≤ 1 := by
  have D := (delta_pos d).le
  have small : delta d ≤ 1/8 := by
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show 3 ≤ d by omega)).trans_eq
    norm_num
  have h : 1/2 ≤ ratio d := by dsimp [ratio]; linarith
  have rr : 0 < ratio d := by linarith
  have cap : ratio d ≤ 1 := by dsimp [ratio]; linarith
  have inv : (ratio d)⁻¹ ≤ 2 := by rw [inv_le_comm₀ rr (by norm_num)]; norm_num; linarith
  refine ⟨rr,inv,?_⟩
  let z := (1/2:ℝ)*(ratio d)⁻¹
  have zr : z*ratio d=1/2 := by dsimp [z]; field_simp
  have lower : 1/2 ≤ z := le_of_mul_le_mul_right (a:=ratio d) (by rw [zr]; linarith) rr
  have upper : z ≤ 51/100 := le_of_mul_le_mul_right (a:=ratio d) (by rw [zr]; dsimp [ratio]; linarith) rr
  have a := algebra K z (show 0 < d by omega)
  have l := low_value K lower upper
  have pow : delta d ≤ z^d := pow_le_pow_left₀ (by norm_num) lower _
  have diff : -(delta d/8) ≤ 1-2*z := by
    apply le_of_mul_le_mul_right (a:=ratio d) _ rr
    nlinarith only [zr,mul_nonneg D (sub_nonneg.mpr h),show ratio d=1-delta d/16 by rfl]
  have prod := mul_le_mul pow l (by norm_num : (0:ℝ) ≤ 1/8) (by positivity : 0 ≤ z^d)
  rw [T,eval_steps,zval]
  change steps K d z ≤ 1
  by_contra! no
  nlinarith [mul_neg_of_pos_of_neg (show 0 < 1-z by linarith) (show 1-steps K d z < 0 by linarith)]

theorem q_degree (K : Kind) : (Q K).natDegree < 6 := by
  cases K <;> dsimp [Q,extra,Z] <;> compute_degree <;> decide
theorem p_degree (K : Kind) : (P K).natDegree < 6 := by
  cases K <;> dsimp [P,J,entry,Z] <;> compute_degree <;> decide

end
end LunarKernels
