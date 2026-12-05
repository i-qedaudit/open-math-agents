import ExtensionWords

namespace TreeWronskian.ParentTree

open Equiv Finset
open scoped Classical

private theorem respects_pairwise {V : Type*} [LinearOrder V] (p : V → V) (w : List V)
    (h : ∀ a ∈ w, p a≠a) : respects p w ↔ w.Pairwise (fun a b => p a≠b) := by
  induction w with
  | nil => simp [respects]
  | cons a w ih =>
    rw [respects,List.pairwise_cons,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have ha := h a List.mem_cons_self
    simp only [List.mem_cons,not_or,ha,not_false_eq_true,true_and]
    constructor
    · exact fun ⟨hn,hw⟩ => ⟨fun b hb he => hn (he ▸ hb),hw⟩
    · exact fun ⟨hn,hw⟩ => ⟨fun hh => hn _ hh rfl,hw⟩

theorem extension_order {m : ℕ} (T : ParentTree m) (σ : Perm (Fin (m+1))) :
    σ ∈ T.extensionPerms ↔ ∀ j : Fin m, σ.symm (T.parent j) < σ.symm j.succ := by
  classical
  have equivWord (hz : σ 0=0) :
      respects T.predecessor (tailWord σ) ↔
        ∀ (a b : Fin (m+1)), a<b → T.predecessor (σ a)≠σ b := by
    have hs (v) (hv : v ∈ tailWord σ) : v ∈ nonroots m := by
      rw [←tailWord_set σ hz]
      exact List.mem_toFinset.mpr hv
    rw [respects_pairwise _ _ (fun a ha => (T.predecessor_lt a (hs a ha)).ne)]
    have hp : (∀ a b, a<b → T.predecessor (σ a)≠σ b) ↔
        (List.ofFn (fun i => σ i)).Pairwise (fun a b => T.predecessor a≠b) :=
      ⟨fun h => List.pairwise_ofFn.mpr (fun {_ _} hij => h _ _ hij),fun h _ _ hij => List.pairwise_ofFn.mp h hij⟩
    rw [hp,word_zero _ hz,List.pairwise_cons]
    have hn (b) (hb : b ∈ tailWord σ) : T.predecessor 0 ≠ b := by
      change (0 : Fin (m+1)) ≠ b
      exact (mem_erase.mp (hs b hb)).1.symm
    exact ⟨fun h => ⟨hn,h⟩, And.right⟩
  simp only [extensionPerms,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hz,hw⟩ j
    by_contra! h
    have hn : σ.symm j.succ ≠ σ.symm (T.parent j) := fun he => (T.before j).ne (σ.symm.injective he).symm
    have hp := (equivWord hz).mp hw _ _ (lt_of_le_of_ne h hn)
    apply hp
    simp [predecessor]
  · intro ho
    have hz : σ 0=0 := by
      by_contra hn
      let j := (σ 0).pred hn
      have h := ho j
      rw [show j.succ=σ 0 from Fin.succ_pred _ _, σ.symm_apply_apply] at h
      exact (Fin.not_lt_zero _ h)
    refine ⟨hz,(equivWord hz).mpr ?_⟩
    intro a b hab he
    by_cases ha : σ a=0
    · have haz : a=0 := σ.injective (ha.trans hz.symm)
      have hzero : σ b=0 := by simpa [ha,predecessor] using he.symm
      exact hab.ne (haz.trans (σ.injective (hzero.trans hz.symm)).symm)
    · let j := (σ a).pred ha
      have hj : j.succ=σ a := Fin.succ_pred _ _
      have hp : T.parent j=σ b := by simpa only [←hj,predecessor,Fin.cons_succ] using he
      have hg := ho j
      rw [hj,hp,σ.symm_apply_apply,σ.symm_apply_apply] at hg
      exact hab.asymm hg

theorem matching_unique {m : ℕ} (T : ParentTree m) {A B : Fin (m+1) → Fin (m+1)}
    (hi : Function.Involutive A) (hj : Function.Involutive B)
    (ha : ∀ v, T.graph.Adj v (A v)) (hb : ∀ v, T.graph.Adj v (B v)) : A=B := by
  classical
  by_contra h
  let s := univ.filter fun v => A v≠B v
  have hs : s.Nonempty := by
    rw [funext_iff] at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  let v := s.max' hs
  have hv : A v≠B v := (mem_filter.mp (s.max'_mem hs)).2
  have hA : A v ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro he
    apply hv
    have he' : B (A v)=v := he.symm.trans (hi v)
    simpa [hj (A v)] using congrArg B he'
  have hB : B v ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro he
    apply hv
    have he' : A (B v)=v := he.trans (hj v)
    simpa [hi (B v)] using (congrArg A he').symm
  have h1 : A v<v := lt_of_le_of_ne (s.le_max' _ hA) (ha v).ne.symm
  have h2 : B v<v := lt_of_le_of_ne (s.le_max' _ hB) (hb v).ne.symm
  have hn : v≠0 := fun he => by rw [he] at h1; exact Fin.not_lt_zero _ h1
  let j := v.pred hn
  have heg : j.succ=v := Fin.succ_pred _ _
  apply hv
  exact ((T.adj_succ j (heg ▸ h1)).mp (heg ▸ (ha v).symm)).trans
    ((T.adj_succ j (heg ▸ h2)).mp (heg ▸ (hb v).symm)).symm

end TreeWronskian.ParentTree
