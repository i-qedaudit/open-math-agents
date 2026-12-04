import OMAReductions.R_oeis_a069803_R1

/-!
# Five-digit prime palindromes

A five-digit palindrome is determined by its first three digits. For each prime
among these candidates there is a prime at most 30 integers later, with no
palindrome through that prime. Trial division through 317 suffices for all the
prime witnesses. Both finite searches below are checked inside the kernel.
-/

namespace OMA.PalindromeFive

private abbrev mirror (k : ℕ) : ℕ := 100*k + 10*(k/10%10) + k/100

private theorem shape {p : ℕ} (hl : 10000 ≤ p) (hu : p < 100000)
    (h : (Nat.digits 10 p).reverse = Nat.digits 10 p) : p = mirror (p / 100) := by
  have base : 1 < (10:ℕ) := by decide
  rw [Nat.digits_eq_cons_digits_div base (by omega : p ≠ 0),
      Nat.digits_eq_cons_digits_div base (by omega : p/10 ≠ 0),
      Nat.digits_eq_cons_digits_div base (by omega : p/10/10 ≠ 0),
      Nat.digits_eq_cons_digits_div base (by omega : p/10/10/10 ≠ 0),
      Nat.digits_eq_cons_digits_div base (by omega : p/10/10/10/10 ≠ 0)] at h
  have hz : p/10/10/10/10/10 = 0 := by omega
  simp [hz, Nat.digits_zero] at h
  have div100 (n : ℕ) : n / 100 = n / 10 / 10 := by rw [Nat.div_div_eq_div_mul]
  simp only [mirror, div100]
  omega

private def trials (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => decide (¬ d ∣ n) && trials n k (d+1)

private theorem trials_spec (n k d : ℕ) :
    trials n k d = true ↔ ∀ t, d ≤ t → t < d+k → ¬t ∣ n := by
  induction k generalizing d with
  | zero =>
    simp only [trials, Nat.add_zero, true_iff]
    intro t ht hu
    omega
  | succ k ih =>
    simp only [trials, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨hd, ht⟩ t h₁ h₂
      rcases eq_or_lt_of_le h₁ with rfl | hlt
      · exact hd
      · exact ht t (by omega) (by omega)
    · intro h
      exact ⟨h d le_rfl (by omega), fun t ht hu => h t (by omega) (by omega)⟩

private abbrev tested (n : ℕ) := trials n 316 2

private theorem tested_iff {n : ℕ} (hl : 318 ≤ n) (hu : n < 100000) :
    tested n = true ↔ n.Prime := by
  rw [tested, trials_spec]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, fun m hm hsq => h m hm ?_⟩
    have hs := Nat.sqrt_le n
    have hm2 := Nat.mul_le_mul hsq hsq
    by_contra! hbig
    have hbad := Nat.mul_le_mul hbig hbig
    omega
  · intro hp t ht hhi ht'
    rcases hp.eq_one_or_self_of_dvd t ht' with h | h <;> omega

private abbrev gap (p : ℕ) : Prop :=
  ∃ d : Fin 31, 0 < d.val ∧ p+d.val < 100000 ∧ tested (p+d.val) = true ∧
    ∀ j : Fin (d.val+1), 0 < j.val → p+j.val ≠ mirror ((p+j.val)/100)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem chunks (b : Fin 10) : ∀ i : Fin 100,
    let k := 100*b.val+i.val
    100 ≤ k → tested (mirror k) = true → gap (mirror k) := by
  unfold gap
  fin_cases b <;> decide +kernel

theorem five {p q : ℕ} (hl : 10000 ≤ p) (hu : p < 100000) (hp : p.Prime)
    (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (hpq : p < q)
    (hn : ∀ r : ℕ, p < r → r < q → ¬r.Prime)
    (hqpal : (Nat.digits 10 q).reverse = Nat.digits 10 q) : False := by
  have hs := shape hl hu hpal
  let k := p/100
  have he : 100*(k/100)+k%100 = k := by omega
  have hw := chunks ⟨k/100, by dsimp [k]; omega⟩ ⟨k%100, by omega⟩
  change 100 ≤ 100*(k/100)+k%100 → tested (mirror (100*(k/100)+k%100)) = true →
      gap (mirror (100*(k/100)+k%100)) at hw
  rw [he] at hw
  change 100 ≤ p/100 → tested (mirror (p/100)) = true → gap (mirror (p/100)) at hw
  rw [← hs] at hw
  obtain ⟨d, hd, hu', ht, hnp⟩ := hw (by omega) ((tested_iff (by omega) hu).mpr hp)
  have hr := (tested_iff (by omega) hu').mp ht
  have hq : q ≤ p+d.val := by
    by_contra! hlt
    exact hn (p+d.val) (by omega) hlt hr
  have h := hnp ⟨q-p, by omega⟩ (by dsimp; omega)
  change p+(q-p) ≠ mirror ((p+(q-p))/100) at h
  rw [Nat.add_sub_of_le hpq.le] at h
  exact h (shape (by omega) (by omega) hqpal)

end OMA.PalindromeFive

theorem OMA.solution : OMA.R_oeis_a069803_R1.H1 := by
  intro p q hl hu hp hpal hnext hqpal
  exact OMA.PalindromeFive.five hl hu hp hpal hnext.2.1 hnext.2.2 hqpal
