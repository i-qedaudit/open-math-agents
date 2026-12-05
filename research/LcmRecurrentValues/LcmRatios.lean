import LcmJointValues
import CloitreSource

namespace LcmValues

/-- The comparison uses only the seed at one and the recurrence at positive inputs. -/
theorem term_unique {K u : ℕ} {x : ℕ → ℕ} (init : x 1 = u)
    (rec : ∀ n, 1 ≤ n → x (n+1) = K*x n + Nat.lcm (x n) (n+1))
    {n : ℕ} (hn : 1 ≤ n) : x n = term K u n := by
  induction n, hn using Nat.le_induction with
  | base => exact init
  | succ n hn ih =>
    rw [rec n hn,ih]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rfl

theorem literal_ratio {K u : ℕ} {x : ℕ → ℕ} (hu : 0 < u) (init : x 1 = u)
    (rec : ∀ n, 1 ≤ n → x (n+1) = K*x n + Nat.lcm (x n) (n+1))
    {n : ℕ} (hn : 2 ≤ n) : x n / x (n-1) - K = quot K u n := by
  rw [term_unique init rec (by omega : 1 ≤ n),term_unique init rec (by omega : 1 ≤ n-1)]
  exact quotient_ratio K hu hn

/-- Classification of the literal successive ratios of every trajectory. -/
theorem ratio_values {K u : ℕ} {x : ℕ → ℕ} (hu : 0 < u) (init : x 1 = u)
    (rec : ∀ n, 1 ≤ n → x (n+1) = K*x n + Nat.lcm (x n) (n+1)) (d : ℕ) :
    {n : ℕ | 2 ≤ n ∧ x n / x (n-1) - K = d}.Infinite ↔ d=1 ∨ d.Prime ∧ d ∣ K := by
  rw [←recurrent_values K hu d]
  apply Iff.of_eq
  apply congrArg Set.Infinite
  ext n
  by_cases hn : 2 ≤ n
  · simp only [Set.mem_ofPred_eq, hn, true_and, literal_ratio hu init rec hn]
  · simp [hn]

theorem ratio_joint {K u J v : ℕ} {x y : ℕ → ℕ} (hu : 0 < u) (hv : 0 < v)
    (x1 : x 1 = u) (y1 : y 1 = v)
    (xx : ∀ n, 1 ≤ n → x (n+1) = K*x n + Nat.lcm (x n) (n+1))
    (yy : ∀ n, 1 ≤ n → y (n+1) = J*y n + Nat.lcm (y n) (n+1)) (a b : ℕ) :
    {n : ℕ | 2 ≤ n ∧ x n / x (n-1)-K = a ∧ y n / y (n-1)-J = b}.Infinite ↔
      joint K u J v a b := by
  unfold joint
  apply Iff.of_eq
  apply congrArg Set.Infinite
  ext n
  by_cases hn : 2 ≤ n
  · simp only [Set.mem_ofPred_eq,hn,true_and,literal_ratio hu x1 xx hn,literal_ratio hv y1 yy hn]
  · simp [hn]

private theorem oeis_step (n : ℕ) (hn : 1 ≤ n) :
    OeisA135508.x (n+1) = 2*OeisA135508.x n + Nat.lcm (OeisA135508.x n) (n+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

theorem oeis_index {i : ℕ} (hi : 1 ≤ i) : OeisA135508.a i = quot 2 1 (i+1) := by
  rw [OeisA135508.a,if_neg (by omega)]
  simpa only [Nat.add_one_sub_one] using literal_ratio (by decide : 0 < 1)
    (rfl : OeisA135508.x 1 = 1) oeis_step (n:=i+1) (by omega)

theorem oeis_recurrent (d : ℕ) : {i : ℕ | OeisA135508.a i = d}.Infinite ↔ d=1 ∨ d=2 := by
  have equivalence : {i : ℕ | OeisA135508.a i = d}.Infinite ↔
      {n : ℕ | 2 ≤ n ∧ quot 2 1 n=d}.Infinite := by
    rw [Set.infinite_iff_exists_gt,Set.infinite_iff_exists_gt]
    constructor
    · intro hits B
      obtain ⟨i,hi,big⟩ := hits (B+1)
      exact ⟨i+1,⟨by omega,(oeis_index (by omega : 1 ≤ i)) ▸ hi⟩,by omega⟩
    · intro hits B
      obtain ⟨n,hn,big⟩ := hits (B+2)
      refine ⟨n-1,?_,by omega⟩
      change OeisA135508.a (n-1) = d
      rw [oeis_index (by omega),Nat.sub_add_cancel (by omega)]
      exact hn.2
  rw [equivalence,recurrent_values 2 (by decide : 0 < 1)]
  constructor
  · rintro (one | ⟨pp,dd⟩)
    · exact Or.inl one
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dd)
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨Nat.prime_two,dvd_rfl⟩

/-- The OEIS has index i = n-1 for the input n of the recurrence. -/
theorem oeis_twos {i : ℕ} (hi : 1 ≤ i) : OeisA135508.a i = 2 ↔ ∃ j : ℕ, i+1 = 2*4^j := by
  have h : (2+2:ℕ).factorization 2 = 2 := by decide +kernel
  have exp (j : ℕ) : 2^(preExponent 2 1 2 j+1) = 2*4^j := by
    simp only [preExponent, Nat.factorization_one, Finsupp.zero_apply,zero_add,h]
    rw [mul_comm j 2, pow_succ', pow_mul]
    rfl
  rw [oeis_index hi]
  constructor
  · intro eq
    obtain ⟨j,hj⟩ := (forced_iff (by decide : 0 < 1) Nat.prime_two (K:=2) dvd_rfl (by omega : 2 ≤ i+1)).mp
      (by rw [eq])
    exact ⟨j,hj.trans (exp j)⟩
  · rintro ⟨j,hj⟩
    rw [hj,←exp]
    exact forced_input (by decide : 0 < 1) Nat.prime_two dvd_rfl j

end LcmValues
