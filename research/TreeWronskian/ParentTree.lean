import NonedgeCoefficient

namespace TreeWronskian

open Finset MvPolynomial Wronskian
open scoped BigOperators Classical

/-- An ordered rooted tree, with the root numbered zero and parents preceding children. -/
structure ParentTree (m : ℕ) where
  parent : Fin m → Fin (m+1)
  before : ∀ i, parent i < i.succ

namespace ParentTree

def graph {m : ℕ} (T : ParentTree m) : SimpleGraph (Fin (m+1)) where
  Adj a b := ∃ i, (a=T.parent i ∧ b=i.succ) ∨ (b=T.parent i ∧ a=i.succ)
  symm := ⟨by rintro a b ⟨i,h|h⟩; exact ⟨i,Or.inr h⟩; exact ⟨i,Or.inl h⟩⟩
  loopless := ⟨by rintro a ⟨i,⟨h1,h2⟩|⟨h1,h2⟩⟩ <;> exact (T.before i).ne (h1.symm.trans h2)⟩

theorem adj_succ {m : ℕ} (T : ParentTree m) {a : Fin (m+1)} (j : Fin m) (h : a<j.succ) :
    T.graph.Adj a j.succ ↔ a=T.parent j := by
  constructor
  · rintro ⟨i,⟨ha,hi⟩|⟨hp,ha⟩⟩
    · exact Fin.succ_inj.mp hi ▸ ha
    · exact (not_lt_of_ge h.le (hp ▸ ha ▸ T.before i)).elim
  · exact fun ha => ⟨j,Or.inl ⟨ha,rfl⟩⟩

theorem graph_earlier {m : ℕ} (T : ParentTree m) : earlier T.graph := by
  intro j
  refine Fin.cases (by simp) (fun k _ => ?_) j
  exact ⟨T.parent k,T.before k,(T.adj_succ k (T.before k)).mpr rfl⟩

theorem graph_triangleFree {m : ℕ} (T : ParentTree m) : triangleFree T.graph := by
  have uniqueEarlier (z x y : Fin (m+1)) (hx : x<z) (hy : y<z) (ha : T.graph.Adj x z)
      (hb : T.graph.Adj y z) : x=y := by
    revert hx hy ha hb
    refine Fin.cases (by simp) (fun k hx hy ha hb => ?_) z
    exact ((T.adj_succ k hx).mp ha).trans ((T.adj_succ k hy).mp hb).symm
  intro a b c hab hac hbc
  rcases lt_or_gt_of_ne hab.ne with hab'|hab' <;>
    rcases lt_or_gt_of_ne hac.ne with hac'|hac' <;>
    rcases lt_or_gt_of_ne hbc.ne with hbc'|hbc'
  all_goals first
    | exact hab.ne (uniqueEarlier c a b hac' hbc' hac hbc)
    | exact hac.ne (uniqueEarlier b a c hab' hbc' hab hbc.symm)
    | exact hbc.ne (uniqueEarlier a b c hab' hac' hab.symm hac.symm)
    | omega

noncomputable def position {m : ℕ} {R : Type*} [AddMonoid R] (T : ParentTree m)
    (t : Fin m → R) (v : Fin (m+1)) : R :=
  if h : v.val=0 then 0 else
    let i : Fin m := ⟨v.val-1,by omega⟩
    position T t (T.parent i) + t i
termination_by v.val
decreasing_by
  have he : i.succ=v := by apply Fin.ext; change v.val-1+1=v.val; omega
  have hp := T.before i
  rw [he] at hp
  exact hp

theorem position_zero {m : ℕ} {R : Type*} [AddMonoid R] (T : ParentTree m) (t : Fin m → R) :
    T.position t 0=0 := by rw [position]; simp

theorem position_succ {m : ℕ} {R : Type*} [AddMonoid R] (T : ParentTree m) (t : Fin m → R) (j : Fin m) :
    T.position t j.succ = T.position t (T.parent j)+t j := by
  rw [position]
  simp

theorem position_degree {m : ℕ} {K : Type*} [Field K] (T : ParentTree m) (v : Fin (m+1)) :
    ((T.position X v : MvPolynomial (Fin m) K)).totalDegree ≤ 1 := by
  refine (measure (fun j : Fin (m+1) => j.val)).wf.induction (C := fun b => ((T.position X b : MvPolynomial (Fin m) K)).totalDegree ≤ 1) v ?_
  intro v ih
  revert ih
  refine Fin.cases (by simp [position_zero]) (fun j ih => ?_) v
  rw [position_succ]
  exact (totalDegree_add _ _).trans (max_le (ih _ (T.before j)) (by simp))

theorem lower_succ {m : ℕ} (T : ParentTree m) (j : Fin m) :
    lowerNonedges T.graph j.succ = (Iio j.succ).erase (T.parent j) := by
  ext i
  simp only [lowerNonedges,mem_filter,mem_univ,true_and,mem_erase,mem_Iio]
  by_cases h : i<j.succ
  · simp [h,T.adj_succ j h]
  · simp [h]

noncomputable def orderedVand {n : ℕ} {R : Type*} [CommRing R] (f : Fin n → R) : R :=
  ∏ j, ∏ i ∈ Iio j, (f j - f i)

theorem split_edges {m : ℕ} {R : Type*} [CommRing R] (T : ParentTree m) (f : Fin (m+1) → R) :
    orderedVand f = (∏ j : Fin m, (f j.succ-f (T.parent j))) * nonedgeProduct T.graph f := by
  have hz : lowerNonedges T.graph 0 = ∅ := by ext i; simp [lowerNonedges]
  have hb : Iio (0 : Fin (m+1)) = ∅ := by ext i; simp
  unfold orderedVand
  rw [column_product,Fin.prod_univ_succ,Fin.prod_univ_succ (fun j => ∏ i ∈ lowerNonedges T.graph j, (f j-f i))]
  simp only [hb,prod_empty,one_mul,hz]
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [lower_succ]
  exact (mul_prod_erase _ _ (mem_Iio.mpr (T.before j))).symm

end ParentTree

end TreeWronskian
