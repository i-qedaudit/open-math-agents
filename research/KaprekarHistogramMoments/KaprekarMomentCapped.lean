import KaprekarMomentConvolution

/-! Finite binomial sums for weighted occupancy vectors with a slack coordinate. -/
namespace KaprekarMomentBasis
open Finset
open Finset.HasAntidiagonal

def kernel (q i n : ℕ) := (n+q).choose (q+i)

def addBin (t : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ z ∈ antidiagonal n, (z.1+1)^t*f z.2

theorem addBin_kernel (t q i n : ℕ) :
    addBin t (kernel q i) n =
      ∑ l ∈ range (t+1), coeff t l * kernel (q+1) (i+l) n := by
  unfold addBin
  simp_rw [← expansion t, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Nat.mul_assoc]
  rw [← Finset.mul_sum]
  apply congrArg (coeff t l * ·)
  unfold kernel
  rw [occupancy_convolution]
  congr 1
  omega

def total : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], f => f
  | t :: ts, f => total ts (addBin t f)

private theorem addBin_sum {α : Type*} (t : ℕ) (s : Finset α) (c : α → ℕ)
    (f : α → ℕ → ℕ) (n : ℕ) :
    addBin t (fun j => ∑ i ∈ s, c i * f i j) n =
    ∑ i ∈ s, c i * addBin t (f i) n := by
  unfold addBin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem total_sum {α : Type*} (ts : List ℕ) (s : Finset α) (c : α → ℕ)
    (f : α → ℕ → ℕ) (n : ℕ) :
    total ts (fun j => ∑ i ∈ s, c i * f i j) n =
    ∑ i ∈ s, c i * total ts (f i) n := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [total]
    have e : addBin t (fun j => ∑ i ∈ s, c i * f i j) =
        fun j => ∑ i ∈ s, c i * addBin t (f i) j := funext (addBin_sum t s c f)
    rw [e]
    exact ih _

def binomialSum : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], q, i, n => kernel q i n
  | t :: ts, q, i, n => ∑ l ∈ range (t+1), coeff t l * binomialSum ts (q+1) (i+l) n

theorem total_kernel (ts : List ℕ) (q i n : ℕ) :
    total ts (kernel q i) n = binomialSum ts q i n := by
  induction ts generalizing q i with
  | nil => rfl
  | cons t ts ih =>
    simp only [total,binomialSum]
    rw [show addBin t (kernel q i) = _ from funext (addBin_kernel t q i),total_sum]
    simp_rw [ih]

theorem capped_moment (ts : List ℕ) (n : ℕ) :
    total ts (fun _ => 1) n = binomialSum ts 0 0 n := by
  rw [show (fun _ : ℕ => 1) = kernel 0 0 by funext j; simp [kernel],total_kernel]

end KaprekarMomentBasis
