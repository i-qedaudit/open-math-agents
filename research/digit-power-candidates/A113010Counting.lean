import A113010Intervals

/-! Exact multiplicities of the necessary conditions for each digit length. -/

namespace A113010Candidates
open Finset

theorem strip_lower {d : ℕ} (hd : 10 ≤ d) : 1 < phase d 1 := by
  have h : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have ht : 1 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).2
    (Real.exp_one_lt_three.trans (by norm_num))
  have hlog := Real.log_lt_sub_one_of_pos (x := (d:ℝ)) (by linarith) (by linarith)
  unfold phase
  apply (lt_div_iff₀ (Real.log_pos h)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr ht.le)]

theorem strip_width {d : ℕ} (hd : 10 ≤ d) : phase d 0 - phase d 1 ≤ 1 := by
  have hdreal : (10:ℝ) ≤ d := by exact_mod_cast hd
  have h := Real.log_le_log (by norm_num : (0:ℝ)<10) hdreal
  have pos : 0 < Real.log (d:ℝ) := Real.log_pos (by linarith)
  have eq : phase d 0 - phase d 1 = Real.log 10/Real.log d := by unfold phase; ring
  rw [eq,div_le_one pos]
  exact h

theorem strip_unique {d : ℕ} (hd : 10 ≤ d) {s t : ℤ}
    (hs : phase d 1 ≤ (s:ℝ) ∧ (s:ℝ) < phase d 0)
    (ht : phase d 1 ≤ (t:ℝ) ∧ (t:ℝ) < phase d 0) : s=t := by
  have width := strip_width hd
  rcases lt_trichotomy s t with h|h|h
  · have gap : (s:ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast (show s+1 ≤ t by omega)
    linarith [hs.1, ht.2]
  · exact h
  · have gap : (t:ℝ)+1 ≤ (s:ℝ) := by exact_mod_cast (show t+1 ≤ s by omega)
    linarith [ht.1, hs.2]

abbrev Cell := Σ _ : Fin 9 × Fin 18, ℤ

noncomputable def cells (d : ℕ) : Finset Cell :=
  (classes.filter fun ar => ar.1.val=d%9).sigma
    fun ar => indices (phase d 1) (phase d 0) ar.2.val 18

def cellExponent (a : Cell) : ℤ := a.1.2.val + 18*a.2

theorem cell_facts {d : ℕ} {a : Cell} (ha : a ∈ cells d) :
    a.1 ∈ classes ∧ a.1.1.val = d%9 ∧
      phase d 1 ≤ (cellExponent a : ℝ) ∧ (cellExponent a : ℝ) < phase d 0 := by
  rcases mem_sigma.mp ha with ⟨hr,hk⟩
  obtain ⟨hclass,hd⟩ := mem_filter.mp hr
  have eq : (cellExponent a : ℝ) = a.1.2.val+18*(a.2:ℝ) := by simp [cellExponent]
  rw [eq]
  exact ⟨hclass,hd,(mem_indices (by norm_num : (0:ℝ)<18)).mp hk⟩

theorem candidate_cell {d s : ℕ} (hd : 10 ≤ d) (h : Candidate d s) :
    ∃ a ∈ cells d, cellExponent a = s := by
  have hstrip := (length_strip hd).mp h.1
  have hs : 2 ≤ s := by
    have gt : (1:ℝ)<s := (strip_lower hd).trans_le hstrip.1
    exact_mod_cast (show (1:ℝ)<s from gt)
  let ar : Fin 9 × Fin 18 := (⟨d%9,Nat.mod_lt _ (by decide)⟩,⟨s%18,Nat.mod_lt _ (by decide)⟩)
  let a : Cell := ⟨ar,(s/18:ℕ)⟩
  have id : cellExponent a = s := by
    change ((s%18:ℕ):ℤ)+18*((s/18:ℕ):ℤ)=s
    omega
  refine ⟨a,mem_sigma.mpr ⟨mem_filter.mpr ⟨(residue_iff d s hs).mp h.2,rfl⟩,?_⟩,id⟩
  apply (mem_indices (by norm_num : (0:ℝ)<18)).mpr
  have eq : (a.1.2.val:ℝ) + 18*(a.2:ℝ) = (s:ℝ) := by
    have hreal := congrArg (fun z : ℤ => (z:ℝ)) id
    simpa only [cellExponent,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using hreal
  rw [eq]
  exact hstrip

theorem cell_candidate {d : ℕ} (hd : 10≤d) {a : Cell} (h : a ∈ cells d) :
    Candidate d (cellExponent a).toNat := by
  obtain ⟨hc,ha,lo,hi⟩ := cell_facts h
  have gt : (1:ℝ) < (cellExponent a:ℝ) := (strip_lower hd).trans_le lo
  have hz : 1 < cellExponent a := by exact_mod_cast gt
  have hn : ((cellExponent a).toNat:ℤ)=cellExponent a := Int.toNat_of_nonneg (by omega)
  have hreal : ((cellExponent a).toNat:ℝ)=(cellExponent a:ℝ) := by exact_mod_cast hn
  refine ⟨(length_strip hd).mpr (by simpa only [hreal] using And.intro lo hi),?_⟩
  apply (residue_iff d _ (by omega)).mpr
  have hres : (cellExponent a).toNat%18=a.1.2.val := by
    have hn' : ((cellExponent a).toNat:ℤ) = (a.1.2.val:ℤ)+18*a.2 := hn
    have bound : (a.1.2.val:ℤ) < 18 := by exact_mod_cast a.1.2.isLt
    have rem : ((cellExponent a).toNat:ℤ)%18 = a.1.2.val := by rw [hn']; omega
    exact_mod_cast rem
  have eq : (⟨d%9,Nat.mod_lt _ (by decide)⟩,⟨(cellExponent a).toNat%18,Nat.mod_lt _ (by decide)⟩) = a.1 :=
    Prod.ext (Fin.ext ha.symm) (Fin.ext hres)
  rw [eq]
  exact hc

theorem cells_card_le_one {d : ℕ} (hd : 10≤d) : (cells d).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨⟨a,r⟩,j⟩ hx ⟨⟨b,s⟩,k⟩ hy
  obtain ⟨_,ha,hx'⟩ := cell_facts hx
  obtain ⟨_,hb,hy'⟩ := cell_facts hy
  have same := strip_unique hd hx' hy'
  change (r.val:ℤ)+18*j = (s.val:ℤ)+18*k at same
  change a.val=d%9 at ha
  change b.val=d%9 at hb
  have hab : a=b := Fin.ext (ha.trans hb.symm)
  have hrs : r=s := Fin.ext (by have := r.isLt; have := s.isLt; omega)
  have hjk : j=k := by have := r.isLt; have := s.isLt; omega
  subst b; subst s; subst k; rfl

open scoped Classical in
theorem cells_card {d : ℕ} (hd : 10≤d) :
    (cells d).card = (if ∃ s, Candidate d s then 1 else 0) := by
  classical
  split_ifs with h
  · obtain ⟨s,hs⟩ := h
    obtain ⟨a,ha,_⟩ := candidate_cell hd hs
    have hpos := Finset.card_pos.mpr (show (cells d).Nonempty from ⟨a,ha⟩)
    exact Nat.le_antisymm (cells_card_le_one hd) hpos
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact h ⟨_,cell_candidate hd ha⟩

end A113010Candidates
