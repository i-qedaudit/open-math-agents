import OddPairWords
import OddGridArithmetic

/-! Count the ordered quadrant pairs satisfying the two outside length inequalities. -/
namespace OddBaseCount
open OddDiagrams OddBorders OddPairWords OddMarkedPaths OddGridArithmetic Finset

abbrev Pairs (m : ℕ) := {p : Shape m m × Shape m m // compatible p.1 p.2}
abbrev BothProper (m : ℕ) := {p : Proper m × Proper m // compatible p.1.val p.2.val}

theorem full_left {m : ℕ} (hm : 0 < m) (d : Shape m m) : compatible (full m m) d := by
  unfold compatible
  rw [width_full hm,height_full hm]
  omega

theorem full_right {m : ℕ} (hm : 0 < m) (d : Shape m m) : compatible d (full m m) := by
  unfold compatible
  rw [width_full hm,height_full hm]
  omega

noncomputable def fullCases (m : ℕ) : Shape m m ≃ Unit ⊕ Proper m := by
  classical
  exact {
    toFun := fun d => if h : d=full m m then .inl () else .inr ⟨d,h⟩
    invFun := fun s => s.elim (fun _ => full m m) Subtype.val
    left_inv := fun d => by dsimp only; split_ifs with h; exact h.symm; rfl
    right_inv := by rintro (_|⟨d,h⟩) <;> simp_all }

noncomputable def pairCases {m : ℕ} (hm : 0 < m) :
    Pairs m ≃ Shape m m ⊕ (Proper m ⊕ BothProper m) := by
  classical
  let forward (p : Pairs m) : Shape m m ⊕ (Proper m ⊕ BothProper m) :=
    if h : p.val.1=full m m then .inl p.val.2
    else if e : p.val.2=full m m then .inr (.inl ⟨p.val.1,h⟩)
    else .inr (.inr ⟨(⟨p.val.1,h⟩,⟨p.val.2,e⟩),p.prop⟩)
  let back : Shape m m ⊕ (Proper m ⊕ BothProper m) → Pairs m
    | .inl d => ⟨(full m m,d),full_left hm d⟩
    | .inr (.inl a) => ⟨(a.val,full m m),full_right hm a.val⟩
    | .inr (.inr p) => ⟨(p.val.1.val,p.val.2.val),p.prop⟩
  refine ⟨forward,back,?_,?_⟩
  · rintro ⟨⟨a,b⟩,bound⟩
    dsimp only [forward]
    split_ifs with ha hb
    · subst a; rfl
    · subst b; rfl
    · rfl
  · rintro (d|⟨a,ah⟩|⟨⟨⟨a,ah⟩,⟨b,bh⟩⟩,bound⟩) <;> simp_all [forward,back]

instance split_finite (x y : ℕ) : Finite (Splits x y) :=
  Finite.of_equiv _ (marked x y).symm

theorem pair_word_sum (m : ℕ) :
    (Nat.card (BothProper m) : ℤ) =
      ∑ i ∈ range m, ∑ j ∈ range m, ((i:ℤ)+j+1)*paths i j := by
  have eq := Nat.card_congr ((properPairs m).trans (group m))
  rw [eq,Nat.card_sigma]
  simp_rw [Nat.card_sigma,split_card]
  push_cast
  simp only [paths]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]

theorem white_axes {m : ℕ} (hm : 0 < m) : (Nat.card (Pairs m) : ℤ) = basePairs m := by
  classical
  have single := Nat.card_congr (fullCases m)
  rw [Nat.card_sum, (Nat.card_unique (α:=Unit))] at single
  have comb : (Nat.card (Shape m m) : ℤ) = paths m m := by
    rw [Nat.card_eq_fintype_card,OddDiagrams.card]; rfl
  have proper : (Nat.card (Proper m) : ℤ) = paths m m-1 := by omega
  rw [Nat.card_congr (pairCases hm), Nat.card_sum, Nat.card_sum]
  push_cast
  rw [comb,proper,pair_word_sum]
  rw [← base_from_rectangles]
  ring

end OddBaseCount
