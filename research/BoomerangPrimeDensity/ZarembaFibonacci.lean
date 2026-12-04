import BoomerangPrimePowers

/-! Extremal Euclidean addition runs give the exact affine formula for every Fibonacci prime base. -/
namespace ZarembaFibonacci
open BoomerangWalk BoomerangIntegers BoomerangEuclid BoomerangPrimePowers
open Nat (fib)

/-- The last inequality charges a repeated unit addition to the slack in the coordinate sum. -/
def Bounds (s d x y : ℕ) : Prop :=
  x ≤ fib (s + 2) ∧ y ≤ fib (s + 1) ∧ x + y + s ≤ fib (s + 3) + d

theorem switch {s d x y : ℕ} (h : Bounds s d x y) : Bounds (s + 1) (d + 1) (x + y) x := by
  obtain ⟨a, b, c⟩ := h
  have f := Nat.fib_add_two (n := s + 1)
  have g := Nat.fib_add_two (n := s + 2)
  change fib (s + 3) = fib (s + 1) + fib (s + 2) at f
  change fib (s + 4) = fib (s + 2) + fib (s + 3) at g
  change _ ≤ fib (s + 3) ∧ _ ≤ fib (s + 2) ∧ _ ≤ fib (s + 4) + _
  omega

theorem repeat_step {s d x y : ℕ} (positive : 0 < s) (h : Bounds s d x y) :
    Bounds (s + 1) d (x + y) y := by
  obtain ⟨a, b, c⟩ := h
  have e := Nat.fib_add_two (n := s)
  have f := Nat.fib_add_two (n := s + 1)
  have g := Nat.fib_add_two (n := s + 2)
  have pos := Nat.fib_pos.mpr positive
  change fib (s + 3) = fib (s + 1) + fib (s + 2) at f
  change fib (s + 4) = fib (s + 2) + fib (s + 3) at g
  change _ ≤ fib (s + 3) ∧ _ ≤ fib (s + 2) ∧ _ ≤ fib (s + 4) + _
  omega

theorem one_run {s d x y : ℕ} (h : Bounds s d x y) (u : ℕ) :
    Bounds (s + (u + 1)) (d + 1) ((u + 1) * x + y) x := by
  induction u with
  | zero => simpa [Nat.zero_add] using switch h
  | succ u ih =>
    have next := repeat_step (by omega : 0 < s + (u + 1)) ih
    have eq : (u + 1 + 1) * x + y = ((u + 1) * x + y) + x := by
      rw [Nat.succ_mul (u + 1) x]
      omega
    rw [eq]
    exact next

theorem prefix_bounds {us : List ℕ} (pos : Positive us) :
    Bounds us.sum us.length (whole us).1 (whole us).2 := by
  induction us with
  | nil => exact ⟨by decide, by decide, by decide⟩
  | cons u us ih =>
    have tail := ih (positive_tail pos)
    have pu := pos u (by simp)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    simpa [whole, Nat.add_comm (v + 1) us.sum] using one_run tail v

theorem ones (s : ℕ) : whole (List.replicate s 1) = (fib (s + 2), fib (s + 1)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ, whole, ih]
    change (1 * fib (s + 2) + fib (s + 1), fib (s + 2)) = (fib (s + 3), fib (s + 2))
    rw [show fib (s + 3) = fib (s + 1) + fib (s + 2) from Nat.fib_add_two, one_mul,
      Nat.add_comm (fib (s + 2)) (fib (s + 1))]

theorem depth_budget (s : ℕ) : s ≤ fib (s + 1) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases zero : s = 0
    · subst s; decide
    · have pos := Nat.fib_pos.mpr (show 0 < s by omega)
      change s + 1 ≤ fib (s + 2)
      rw [Nat.fib_add_two]
      omega

theorem square_budget {s : ℕ} (pos : 0 < s) : 2 ^ (s + 1) ≤ fib (s + 2) ^ 2 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  clear pos
  change 2 ^ (u + 2) ≤ fib (u + 3) ^ 2
  induction u using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more u ih _ =>
    have mono : fib (u + 3) ≤ fib (u + 4) := Nat.fib_mono (by omega)
    have add : fib (u + 5) = fib (u + 3) + fib (u + 4) := Nat.fib_add_two
    have double : 2 * fib (u + 3) ≤ fib (u + 5) := by omega
    have sq := Nat.pow_le_pow_left double 2
    change 2 ^ (u + 2) ≤ fib (u + 3) ^ 2 at ih
    change 2 ^ ((u + 2) + 2) ≤ fib (u + 5) ^ 2
    rw [pow_add]
    nlinarith only [sq, ih]

theorem fibonacci_certificate {s : ℕ} (prime : (fib (s + 2)).Prime) :
    Certificate (fib (s + 2)) (fib (s + 1)) (fib (s + 2) * s + fib s) s (s + 1) := by
  let p := fib (s + 2)
  let q₀ := fib (s + 1)
  have ps : 0 < s := by
    by_contra! h
    have : s = 0 := by omega
    subst s
    exact (by decide : ¬ (fib (0 + 2)).Prime) prime
  have pq : 0 < q₀ := Nat.fib_pos.mpr (by omega)
  have step : p = fib s + q₀ := Nat.fib_add_two (n := s)
  have fs := Nat.fib_pos.mpr ps
  have qp : q₀ < p := by omega
  have depth := depth_budget s
  change s ≤ q₀ at depth
  let us : List ℕ := List.replicate s 1
  have pos : Positive us := by
    intro u hu
    have eq : u = 1 := (List.eq_of_mem_replicate hu)
    omega
  have ends : whole us = (p, q₀) := ones s
  have back := decode_whole pos (fuel := p) (by simpa [us] using (show s ≤ p by omega))
  rw [ends] at back
  change runs p q₀ = us at back
  have total : us.sum = s := by simp [us]
  have len : us.length = s := by simp [us]
  have slope₀ : BoomerangEuclid.slope p q₀ = p * s + fib s := by
    rw [BoomerangEuclid.slope, back, total, show p - q₀ = fib s by omega]
  refine ⟨pq, qp, square_budget ps, ?_, slope₀, back ▸ len, ?_⟩
  · change p * s + fib s + s ≤ p * (s + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro j jp
    let q := j.val
    have jq : 0 < q := jp
    have qj : q < p := j.isLt
    obtain ⟨positive, v⟩ := at_prime prime jq qj
    obtain ⟨x, y, pairSum⟩ := prefix_bounds positive
    rw [v] at x y pairSum
    let S := (runs p q).sum
    let d := (runs p q).length
    change p ≤ fib (S + 2) at x
    change q ≤ fib (S + 1) at y
    change p + q + S ≤ fib (S + 3) + d at pairSum
    have least : s ≤ S := by
      by_contra! smaller
      have strict := Nat.fib_add_two_strictMono smaller
      exact (not_lt_of_ge x) strict
    change p * s + fib s ≤ p * S + (p - q) ∧ p * s + fib s + s ≤ (p * S + (p - q)) * 1 + d
    rw [Nat.mul_one]
    by_cases same : S = s
    · rw [same] at y pairSum ⊢
      change q ≤ q₀ at y
      have eq : fib (s + 3) = q₀ + p := Nat.fib_add_two (n := s + 1)
      omega
    · have larger := Nat.mul_le_mul_left p (show s + 1 ≤ S by omega)
      rw [Nat.mul_add, Nat.mul_one] at larger
      omega

theorem formula (s k : ℕ) (prime : (fib (s + 2)).Prime) :
    a (fib (s + 2) ^ (k + 1)) =
      (fib (s + 2) * s + fib s) * fib (s + 2) ^ k + s :=
  affine prime (fibonacci_certificate prime) k

theorem word (s k : ℕ) (prime : (fib (s + 2)).Prime) :
    Realizes (fib (s + 2)) k (fib (s + 1)) (fib (s + 2) * s + fib s) s :=
  realizes prime (fibonacci_certificate prime) k

end ZarembaFibonacci
