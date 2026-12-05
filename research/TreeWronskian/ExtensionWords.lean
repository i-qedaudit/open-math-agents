import GreeneForest
import ParentTree

namespace TreeWronskian.ParentTree

open Finset Equiv Wronskian
open scoped BigOperators Classical

def predecessor {m : ℕ} (T : ParentTree m) : Fin (m+1) → Fin (m+1) := Fin.cons 0 T.parent

def nonroots (m : ℕ) : Finset (Fin (m+1)) := univ.erase 0

def tailWord {m : ℕ} (σ : Perm (Fin (m+1))) := List.ofFn (fun i : Fin m => σ i.succ)

noncomputable def extensionPerms {m : ℕ} (T : ParentTree m) : Finset (Perm (Fin (m+1))) :=
  univ.filter fun σ => σ 0=0 ∧ respects T.predecessor (tailWord σ)

noncomputable def imbalance {m : ℕ} (T : ParentTree m) : ℤ :=
  ∑ σ ∈ T.extensionPerms, (Perm.sign σ : ℤ)

theorem predecessor_lt {m : ℕ} (T : ParentTree m) (i : Fin (m+1)) (hi : i ∈ nonroots m) :
    T.predecessor i < i := by
  revert hi
  refine Fin.cases (by simp [nonroots]) (fun j _ => ?_) i
  exact T.before j

theorem tailWord_nodup {m : ℕ} (σ : Perm (Fin (m+1))) : (tailWord σ).Nodup :=
  List.nodup_ofFn.mpr (σ.injective.comp (Fin.succ_injective m))

theorem word_zero {m : ℕ} (σ : Perm (Fin (m+1))) (hz : σ 0=0) :
    List.ofFn (fun i => σ i) = 0::tailWord σ := by rw [List.ofFn_succ,hz]; rfl

theorem tailWord_set {m : ℕ} (σ : Perm (Fin (m+1))) (hz : σ 0=0) : (tailWord σ).toFinset = nonroots m := by
  ext j
  simp only [tailWord,List.mem_toFinset,List.mem_ofFn,nonroots,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨i,rfl⟩ h
    exact Fin.succ_ne_zero i (σ.injective (h.trans hz.symm))
  · intro h
    obtain ⟨a,rfl⟩ := σ.surjective j
    have ha : a≠0 := fun he => h (he ▸ hz)
    exact ⟨a.pred ha,by rw [Fin.succ_pred]⟩

theorem tailWord_inj {m : ℕ} (T : ParentTree m) : Set.InjOn (@tailWord m) T.extensionPerms := by
  intro u hu v hv he
  have hz : u 0=v 0 := (mem_filter.mp hu).2.1.trans (mem_filter.mp hv).2.1.symm
  have ht := List.ofFn_injective he
  apply Equiv.ext
  exact Fin.cases hz (fun j => congrFun ht j)

theorem exists_ofFn_length {V : Type*} {n : ℕ} (w : List V) (hl : w.length=n) :
    ∃ f : Fin n → V, List.ofFn f=w := by subst n; exact ⟨w.get,List.ofFn_get w⟩

theorem extension_words {m : ℕ} (T : ParentTree m) :
    T.extensionPerms.image tailWord = extensionsOn T.predecessor (nonroots m) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨σ, hs, rfl⟩ := mem_image.mp hw
    obtain ⟨hz,hp⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_orders.mpr ⟨tailWord_nodup σ,tailWord_set σ hz⟩,hp⟩
  · intro hw
    obtain ⟨hs,hp⟩ := mem_filter.mp hw
    obtain ⟨hn,he⟩ := mem_orders.mp hs
    have hl := congrArg Finset.card he
    rw [List.toFinset_card_of_nodup hn,nonroots,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hl
    obtain ⟨g,hg⟩ := exists_ofFn_length w (by simpa using hl)
    have hzero : (0:Fin (m+1)) ∉ w := by
      intro h
      have := List.mem_toFinset.mpr h
      rw [he] at this
      exact notMem_erase _ _ this
    let f : Fin (m+1) → Fin (m+1) := Fin.cons 0 g
    have hf : List.ofFn f = 0::w := by rw [List.ofFn_succ]; simpa [f] using congrArg (List.cons 0) hg
    have hinj : Function.Injective f := List.nodup_ofFn.mp (hf ▸ List.nodup_cons.mpr ⟨hzero,hn⟩)
    let σ : Perm (Fin (m+1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    have hz : σ 0=0 := by change f 0=0; simp [f]
    have ht : tailWord σ=w := by
      change List.ofFn (fun j : Fin m => f j.succ)=w
      simpa only [f,Fin.cons_succ] using hg
    exact mem_image.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,hz,ht ▸ hp⟩,ht⟩

theorem denom_all {m : ℕ} {K : Type*} [Field K] (T : ParentTree m) (f : Fin (m+1) → K) :
    edgeDenom T.predecessor (nonroots m) f (f 0) = ∏ j, (f j.succ-f (T.parent j)) := by
  unfold edgeDenom nonroots
  have he : (univ.erase (0:Fin (m+1))) = (univ : Finset (Fin m)).map (Fin.succEmb m) := by
    ext a
    refine Fin.cases (by simp) (fun j => ?_) a
    simp
  conv_lhs => arg 1; rw [he]
  rw [prod_map]
  refine prod_congr rfl fun j _ => ?_
  change f j.succ - (if T.predecessor j.succ ∈ univ.erase 0 then f (T.predecessor j.succ) else f 0) = _
  rw [show T.predecessor j.succ = T.parent j by simp [predecessor]]
  by_cases h : T.parent j=0 <;> simp [h]

end TreeWronskian.ParentTree
