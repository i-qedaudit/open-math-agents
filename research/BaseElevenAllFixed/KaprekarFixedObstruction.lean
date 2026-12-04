import KaprekarFixedBalance

/-! A digit weight can rule out a chain with arbitrarily many copies of its bands. -/
namespace KaprekarFixedObstruction
open NinePairs NestedKaprekarBands KaprekarFixedBalance

def middleLoss (B : ℤ) (f : ℤ → ℤ) (c : Option ℤ) : ℤ :=
  match c with
  | none => 0
  | some m => f m-f B

def separates (B : ℤ) (f : ℤ → ℤ) (es : List Edge) (c : Option ℤ) : Bool :=
  es.all (fun e => decide (0≤loss B f e)) && decide (0 ≤ middleLoss B f c) &&
    decide (correction B f es < (es.map (loss B f)).sum + middleLoss B f c)

private theorem band_bound {B : ℤ} {f : ℤ → ℤ} {rs : List Band} (pos : copiesPositive rs)
    (nonneg : ∀ e∈edges rs, 0≤loss B f e) :
    ((edges rs).map (loss B f)).sum ≤ totalLoss B f rs := by
  induction rs with
  | nil => simp [edges,totalLoss]
  | cons r rs ih =>
    have p : copiesPositive rs := fun v hv => pos v (List.mem_cons_of_mem _ hv)
    have q : ∀ e∈edges rs, 0≤loss B f e := fun e he => nonneg e (List.mem_cons_of_mem _ he)
    have l := nonneg (edge r) (List.mem_cons_self ..)
    have mul : loss B f (edge r)≤(r.copies:ℤ)*loss B f (edge r) :=
      le_mul_of_one_le_left l (by exact_mod_cast pos r (by simp))
    exact add_le_add mul (ih p q)

theorem admissible {B m : ℤ} {z : ℕ} {rs : List Band} (pos : copiesPositive rs)
    (f : ℤ → ℤ) (bal : totalLoss B f rs+(z:ℤ)*(f m-f B)=correction B f (edges rs)) :
    separates B f (edges rs) (NestedKaprekarBands.midpoint m z)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [separates,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rows,mid⟩,strict⟩ := h
  have bands := band_bound pos rows
  by_cases empty : z=0
  · subst z
    simp [NestedKaprekarBands.midpoint,middleLoss,← bal,not_lt_of_ge bands] at strict
  · simp [NestedKaprekarBands.midpoint,empty,middleLoss] at mid strict
    have vz : (1:ℤ)≤z := by omega
    have centre : f m-f B≤(z:ℤ)*(f m-f B) := le_mul_of_one_le_left (by omega) vz
    omega

end KaprekarFixedObstruction
