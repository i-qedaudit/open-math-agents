import Mathlib

/-! Coefficients of products of linear forms as permanents with repeated columns. -/

noncomputable section
namespace WronskianGrowth
open Finset MvPolynomial

variable {I J K R : Type*}

/-- Separate the second coordinates of a bijection over each fiber of its first coordinate. -/
def fixedFirst (j : J) : {p : J × K // p.1=j} ≃ K where
  toFun p := p.1.2
  invFun k := ⟨(j,k),rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)
  right_inv _ := rfl

def projection (e : I ≃ J × K) : I → J := fun i => (e i).1

def fiberLift (f : I → J) (e : {e : I ≃ J × K // projection e = f}) (j : J) :
    {i // f i=j} ≃ K :=
  (e.val.subtypeEquiv (p := fun i => f i=j) (q := fun p => p.1=j) (fun i => by
    rw [show (e.val i).1 = f i from congrFun e.property i])).trans (fixedFirst j)

def assembleLifts (f : I → J) (g : ∀ j, {i // f i=j} ≃ K) : I ≃ J × K :=
  ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight g)).trans (Equiv.sigmaEquivProd J K)

def liftEquiv (f : I → J) :
    {e : I ≃ J × K // projection e = f} ≃ (∀ j, {i // f i=j} ≃ K) where
  toFun := fiberLift f
  invFun g := ⟨assembleLifts f g, rfl⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    exact (congrFun e.property i).symm
    rfl
  right_inv g := by
    funext j
    ext x
    rcases x with ⟨i,hi⟩
    subst j
    rfl

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def balanced (f : I → J) (n : ℕ) : Prop := ∀ j, Fintype.card {i // f i=j} = n

instance decidableBalanced (f : I → J) (n : ℕ) : Decidable (balanced f n) :=
  inferInstanceAs (Decidable (∀ j, Fintype.card {i // f i=j} = n))

theorem card_lifts (f : I → J) (n : ℕ) :
    Fintype.card {e : I ≃ J × Fin n // projection e = f} =
      if balanced f n then n.factorial ^ Fintype.card J else 0 := by
  classical
  rw [Fintype.card_congr (liftEquiv (K := Fin n) f)]
  by_cases hb : balanced f n
  · rw [if_pos hb, Fintype.card_pi]
    have hc (j : J) : Fintype.card ({i // f i=j} ≃ Fin n) = n.factorial := by
      let e := Fintype.equivOfCardEq (show Fintype.card {i // f i=j} = Fintype.card (Fin n) by
        rw [Fintype.card_fin, hb j])
      rw [Fintype.card_equiv e, hb j]
    simp [hc]
  · rw [if_neg hb]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun g => hb (fun j => by simpa using Fintype.card_congr (g j))⟩

def occupancy (f : I → J) : J →₀ ℕ := ∑ i, Finsupp.single (f i) 1

omit [Fintype J] [DecidableEq I] in
theorem occupancy_apply (f : I → J) (j : J) :
    occupancy f j = Fintype.card {i // f i=j} := by
  classical
  simp [occupancy, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]

def profile (n : ℕ) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

omit [DecidableEq I] in
theorem occupancy_eq_iff (f : I → J) (n : ℕ) : occupancy f = profile n ↔ balanced f n := by
  constructor
  · intro he j
    rw [← occupancy_apply]
    exact DFunLike.congr_fun he j
  · intro he
    ext j
    exact (occupancy_apply f j).trans (he j)

variable [CommSemiring R]

def linearProduct (a : I → J → R) : MvPolynomial J R :=
  ∏ i, ∑ j, monomial (Finsupp.single j 1) (a i j)

theorem assignment_coefficient (a : I → J → R) (n : ℕ) :
    (linearProduct a).coeff (profile n) =
      ∑ f : I → J, (if balanced f n then ∏ i, a i (f i) else 0) := by
  classical
  rw [linearProduct, Fintype.prod_sum, coeff_sum]
  apply sum_congr rfl
  intro f _
  rw [← monomial_sum_prod, coeff_monomial]
  change (if occupancy f = profile n then _ else _) = _
  simp only [occupancy_eq_iff]

/-- The permanent with distinct finite row and column types, expressed as a sum over bijections. -/
def bijectionSum {L : Type*} [Fintype L] [DecidableEq L] (a : I → L → R) : R :=
  ∑ e : I ≃ L, ∏ i, a i (e i)

theorem bijectionSum_square (a : I → I → R) :
    bijectionSum a = Matrix.permanent (Matrix.of a) := by
  rw [← Matrix.permanent_transpose]
  rfl

theorem cloned_permanent (a : I → J → R) (n : ℕ) :
    bijectionSum (fun i (k : J × Fin n) => a i k.1) =
      (n.factorial : R) ^ Fintype.card J * (linearProduct a).coeff (profile n) := by
  classical
  rw [bijectionSum, ← Fintype.sum_fiberwise (projection (I := I) (J := J) (K := Fin n)),
    assignment_coefficient, mul_sum]
  apply sum_congr rfl
  intro f _
  have he (e : {e : I ≃ J × Fin n // projection e = f}) :
      (∏ i, a i (e.val i).1) = ∏ i, a i (f i) :=
    prod_congr rfl (fun i _ => congrArg (a i) (congrFun e.property i))
  simp_rw [he]
  rw [sum_const, card_univ, card_lifts, nsmul_eq_mul]
  split_ifs <;> push_cast <;> simp

end WronskianGrowth
