import LcmJointValues

namespace LcmValues

/-- Explicit ordered pairs for seeds one and coefficients two and six. -/
theorem two_six_pairs (a b : ℕ) :
    joint 2 1 6 1 a b ↔ (a,b) ∈ ([(1,1),(1,2),(1,3),(2,1),(2,2)] : List (ℕ × ℕ)) := by
  constructor
  · intro freq
    have l : {n : ℕ | 2 ≤ n ∧ quot 2 1 n=a}.Infinite := freq.mono (fun _ h => ⟨h.1,h.2.1⟩)
    have r : {n : ℕ | 2 ≤ n ∧ quot 6 1 n=b}.Infinite := freq.mono (fun _ h => ⟨h.1,h.2.2⟩)
    have la : a=1 ∨ a=2 := ((recurrent_values 2 (by decide : 0 < 1) a).mp l).imp_right
      (fun h => (Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).mp h.2)
    have rb : b=1 ∨ b=2 ∨ b=3 := by
      rcases (recurrent_values 6 (by decide : 0 < 1) b).mp r with one | ⟨pb,d⟩
      · exact Or.inl one
      have dd : b ∣ 2*3 := d
      exact Or.inr ((pb.dvd_mul.mp dd).imp ((Nat.prime_dvd_prime_iff_eq pb Nat.prime_two).mp)
        ((Nat.prime_dvd_prime_iff_eq pb Nat.prime_three).mp))
    rcases la with rfl|rfl <;> rcases rb with rfl|rfl|rfl <;> try decide
    exfalso
    have impossible := (recurrent_pairs (K:=2) (J:=6) (by decide : 0<1) (by decide : 0<1) 2 3).mp freq
    rcases impossible with h|h|h|h <;> omega
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [recurrent_pairs (by decide) (by decide)] <;> unfold primeCondition <;> decide +kernel

/-- First-power and second-power initial seeds make the 2-hits alternate for coefficient two. -/
theorem shifted_twos : ¬joint 2 1 2 2 2 2 := by
  rw [joint_same_prime (by decide) (by decide) Nat.prime_two]
  decide +kernel

/-- Coefficients four and eight agree eventually on each fixed divisibility test, for any seeds. -/
theorem four_eight {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∀ d : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (d ∣ quot 4 u n ↔ d ∣ quot 8 v n) := by
  apply (same_divisibility hu hv).mpr
  intro p pp
  have four : p ∣ 4 ↔ p=2 := by
    constructor
    · intro h
      exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow (show p ∣ 2^2 from h))
    · rintro rfl; decide
  have eight : p ∣ 8 ↔ p=2 := by
    constructor
    · intro h
      exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow (show p ∣ 2^3 from h))
    · rintro rfl; decide
  refine ⟨four.trans eight.symm,?_⟩
  intro h
  obtain rfl := four.mp h
  have x : (4+2 : ℕ).factorization 2 = 1 := by decide +kernel
  have y : (8+2 : ℕ).factorization 2 = 1 := by decide +kernel
  rw [x,y]
  exact ⟨rfl,Nat.modEq_one⟩

end LcmValues
