import Mathlib

/-! Positive vectors of bounded total, counted by the stars-and-bars bijection. -/
namespace PrimeSupportGrowth

def Profile (ι : Type*) [Fintype ι] (h : ℕ) :=
  {f : ι → ℕ // (∀ i, 0 < f i) ∧ ∑ i, f i ≤ h}

variable {ι : Type*} [Fintype ι]

private theorem subtract_one_sum (f : ι → ℕ) (hf : ∀ i, 0 < f i) :
    (∑ i, (f i - 1)) + Fintype.card ι = ∑ i, f i := by
  calc
    _ = ∑ i, ((f i - 1) + 1) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun i _ => by have := hf i; omega

private noncomputable def slackEquiv (h : ℕ) (hh : Fintype.card ι ≤ h) :
    Profile ι h ≃ {g : Option ι → ℕ // ∑ i, g i = h - Fintype.card ι} where
  toFun f := ⟨fun x => x.elim (h - ∑ i, f.1 i) (fun i => f.1 i - 1), by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    have := subtract_one_sum f.1 f.2.1
    have := f.2.2
    omega⟩
  invFun g := ⟨fun i => g.1 (some i) + 1, fun _ => Nat.zero_lt_succ _, by
    have hg := g.2
    rw [Fintype.sum_option] at hg
    simp [Finset.sum_add_distrib]
    omega⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have := f.2.1 i
    change f.1 i - 1 + 1 = f.1 i
    omega
  right_inv g := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have hg := g.2
      rw [Fintype.sum_option] at hg
      change h - (∑ i, (g.1 (some i) + 1)) = g.1 none
      simp [Finset.sum_add_distrib]
      omega
    | some i => simp

noncomputable instance profileFintype (h : ℕ) : Fintype (Profile ι h) := by
  classical
  let f (v : Profile ι h) (i : ι) : Fin (h + 1) :=
    ⟨v.1 i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := v.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans v.2.2)⟩
  exact Fintype.ofInjective f fun u v huv => Subtype.ext <| funext fun i =>
    congrArg Fin.val (congrFun huv i)

theorem card_profile (h : ℕ) : Fintype.card (Profile ι h) = h.choose (Fintype.card ι) := by
  classical
  by_cases hh : Fintype.card ι ≤ h
  · let e := (slackEquiv h hh).trans (Sym.equivNatSumOfFintype (Option ι) _).symm
    rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_option]
    rw [show Fintype.card ι + 1 + (h - Fintype.card ι) - 1 = h by omega,
      Nat.choose_symm hh]
  · have empty : IsEmpty (Profile ι h) := ⟨fun f => by
      have := subtract_one_sum f.1 f.2.1
      have := f.2.2
      omega⟩
    rw [Fintype.card_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]

end PrimeSupportGrowth
