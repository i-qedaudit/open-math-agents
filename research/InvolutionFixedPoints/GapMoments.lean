import GapCoordinates

/-! Finite powers suffice for a change of walk coordinates. No spanning or
independence assumption on the vectors g is needed. -/

namespace GapMoments
open DyckContraction GapCoordinates

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def atTime (B : V →ₗ[R] V) (ℓ : V →ₗ[R] R) (n : ℕ) : V →ₗ[R] R :=
  ℓ.comp (B^n)

theorem atTime_succ (B : V →ₗ[R] V) (ℓ : V →ₗ[R] R) (n : ℕ) (v : V) :
    atTime B ℓ (n+1) v = atTime B ℓ n (B v) := by
  simp [atTime, pow_succ, Module.End.mul_apply]

theorem tridiagonal_moments (B : V →ₗ[R] V) (ℓ : V →ₗ[R] R)
    (g : ℕ → V) (a r : ℕ → R) (k : R)
    (boundary : ∀ i, ℓ (g i) = k*spike i)
    (root : B (g 0) = r 1 • g 1 + a 0 • g 0)
    (next : ∀ i, B (g (i+1)) =
      r (i+2) • g (i+2) + a (i+1) • g (i+1) + r (i+1) • g i)
    (n i : ℕ) : atTime B ℓ n (g i) = k*run (sym a r) spike n i := by
  induction n generalizing i with
  | zero => simpa [atTime,run] using boundary i
  | succ n ih =>
    rw [atTime_succ]
    cases i with
    | zero =>
      rw [root]
      simp only [map_add,map_smul,smul_eq_mul,ih,run,sym]
      ring
    | succ i =>
      rw [next]
      simp only [map_add,map_smul,smul_eq_mul,ih,run,sym]
      ring

theorem gap_to_dyck (B : V →ₗ[R] V) (ℓ : V →ₗ[R] R) (g : ℕ → V) (L s q k : R)
    (boundary : ∀ i, ℓ (g i) = k*spike i)
    (root : B (g 0) = edge L s q 1 • g 1 + diagonal L s q 0 • g 0)
    (next : ∀ i, B (g (i+1)) =
      edge L s q (i+2) • g (i+2) + diagonal L s q (i+1) • g (i+1)
      + edge L s q (i+1) • g i)
    (n : ℕ) : L*(1-q)*atTime B ℓ n (g 0) =
      k*run (step (c L s q)) spike (2*(n+1)) 0 := by
  rw [tridiagonal_moments B ℓ g _ _ k boundary root next, fixed_point_moment]
  ring

end GapMoments
