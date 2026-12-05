import Mathlib

namespace LcmValues

/-- The recurrence is indexed starting at one. The value at zero is padding. -/
def term (K u : ℕ) : ℕ → ℕ
  | 0 => u
  | 1 => u
  | n + 2 => K * term K u (n+1) + Nat.lcm (term K u (n+1)) (n+2)

/-- Dividing the input by its common factor with the previous term gives the quotient increment. -/
def quot (K u n : ℕ) : ℕ := n / Nat.gcd (term K u (n-1)) n

theorem term_pos (K : ℕ) {u : ℕ} (hu : 0 < u) (n : ℕ) : 0 < term K u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    cases n with
    | zero => exact hu
    | succ n =>
      change 0 < K * term K u (n+1) + Nat.lcm (term K u (n+1)) (n+2)
      have hl : 0 < Nat.lcm (term K u (n+1)) (n+2) := Nat.lcm_pos ih (by omega)
      omega

theorem step (K u : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    term K u (n+1) = term K u n * (K + quot K u (n+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change K * term K u (n+1) + Nat.lcm (term K u (n+1)) (n+2) = _
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  simp only [quot, Nat.add_one_sub_one, Nat.mul_add, Nat.mul_comm K (term K u (n+1))]

theorem term_chain (K u : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    term K u a ∣ term K u b := by
  induction b, hab using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n hn ih => rw [step K u (by omega)]; exact ih.trans (dvd_mul_right _ _)

theorem quot_pos (K u : ℕ) {n : ℕ} (hn : 0 < n) : 0 < quot K u n :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hn)

theorem quot_dvd (K u n : ℕ) : quot K u n ∣ n :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem quot_le (K u n : ℕ) : quot K u n ≤ n := Nat.div_le_self _ _

theorem quotient_ratio (K : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 2 ≤ n) :
    term K u n / term K u (n-1) - K = quot K u n := by
  have e : n-1+1=n := by omega
  have h := step K u (n:=n-1) (by omega)
  rw [e] at h
  conv_lhs => lhs; lhs; rw [h]
  rw [Nat.mul_div_cancel_left _ (term_pos K hu _)]
  omega

theorem prime_fresh {K u p : ℕ} (hp : p.Prime) (h : ¬ p ∣ term K u (p-1)) :
    quot K u p = p := by
  have hg := (hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
  simp [quot,hg]

theorem valuation_quot (K : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (p : ℕ) :
    (quot K u n).factorization p = n.factorization p - (term K u (n-1)).factorization p := by
  rw [quot, Nat.factorization_div (Nat.gcd_dvd_right _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (term_pos K hu _).ne' hn.ne', Finsupp.inf_apply]
  change n.factorization p - min _ _ = _
  omega

theorem valuation_step (K : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 1 ≤ n) (p : ℕ) :
    (term K u (n+1)).factorization p = (term K u n).factorization p +
      (K + quot K u (n+1)).factorization p := by
  have hq := quot_pos K u (n:=n+1) (by omega)
  rw [step K u hn, Nat.factorization_mul (term_pos K hu _).ne' (by omega), Finsupp.add_apply]

end LcmValues
