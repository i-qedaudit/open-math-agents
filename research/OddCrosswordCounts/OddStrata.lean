import OddGridTrims

/-! Exact cardinality of each center and central-axis stratum. -/
namespace OddStrata
open OddDiagrams OddAxisBands OddGridTrims OddGridArithmetic OddBaseCount

theorem with_full {m : ℕ} (P : Shape m m → Prop) (included : P (full m m)) :
    (Nat.card (WithFull P) : ℤ) = 2*(Nat.card {d // P d} : ℤ)-1 := by
  classical
  let rest := {d : Shape m m // P d ∧ d ≠ full m m}
  let allCases : {d // P d} ≃ Unit ⊕ rest := {
    toFun := fun d => if h : d.val=full m m then .inl () else .inr ⟨d.val,d.prop,h⟩
    invFun := fun s => s.elim (fun _ => ⟨full m m,included⟩) (fun d => ⟨d.val,d.prop.1⟩)
    left_inv := by rintro ⟨d,h⟩; dsimp only; split_ifs with e; exact Subtype.ext e.symm; rfl
    right_inv := by rintro (_|⟨d,yes,ne⟩) <;> simp_all }
  let pairCases : WithFull P ≃ ({d // P d} ⊕ rest) := {
    toFun := fun d => if h : d.val.1=full m m then .inl ⟨d.val.2,d.prop.2.2⟩
                     else .inr ⟨d.val.1,d.prop.2.1,h⟩
    invFun := fun s => s.elim
      (fun d => ⟨(full m m,d.val),Or.inl rfl,included,d.prop⟩)
      (fun d => ⟨(d.val,full m m),Or.inr rfl,d.prop.1,included⟩)
    left_inv := by
      rintro ⟨⟨a,b⟩,e,pa,pb⟩
      dsimp only
      split_ifs with h
      · subst a; rfl
      · have eb : b=full m m := e.resolve_left h
        subst b; rfl
    right_inv := by rintro (⟨d,yes⟩|⟨d,yes,ne⟩) <;> simp_all }
  have one := Nat.card_congr allCases
  have two := Nat.card_congr pairCases
  rw [Nat.card_sum,(Nat.card_unique (α:=Unit))] at one
  rw [Nat.card_sum] at two
  omega

noncomputable def flipBand (m u : ℕ) : {d : Shape m m // colBand u d} ≃ {d : Shape m m // rowBand u d} where
  toFun d := ⟨flip d.val,d.prop⟩
  invFun d := ⟨flip d.val,d.prop⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem no_trim_count {m : ℕ} (hm : 0 < m) : (Nat.card (WhiteFamily m 0 0) : ℤ)= basePairs m := by
  rw [Nat.card_congr (noTrim hm),white_axes hm]

theorem row_trim_count {m u : ℕ} (hm : 0 < m) (up : 0 < u) (small : u ≤ m) :
    (Nat.card (WhiteFamily m u 0) : ℤ) = 2*paths m (m-u)+2*u-1 := by
  rw [Nat.card_congr (rowTrim hm up),with_full _ (full_rowBand m u),one_band_card hm small,
    paths_swap m]
  unfold paths
  push_cast
  ring

theorem col_trim_count {m v : ℕ} (hm : 0 < m) (vp : 0 < v) (small : v ≤ m) :
    (Nat.card (WhiteFamily m 0 v) : ℤ) = 2*paths m (m-v)+2*v-1 := by
  rw [Nat.card_congr (colTrim hm vp),with_full _ (full_colBand m v), Nat.card_congr (flipBand m v),
    one_band_card hm small,paths_swap m]
  unfold paths
  push_cast
  ring

theorem double_trim_count {m u v : ℕ} (hm : 0 < m) (up : 0 < u) (vp : 0 < v) :
    (Nat.card (WhiteFamily m u v) : ℤ) = 1+2*paths (m-u) (m-v) := by
  rw [Nat.card_congr (bothTrim hm up vp),
    with_full _ (show rowBand u (full m m) ∧ colBand v (full m m) from ⟨full_rowBand m u,full_colBand m v⟩),
    two_band_card hm up vp]
  unfold paths
  push_cast
  ring

end OddStrata
