import OMAReductions.R_gillibert_fair_traversal_R1_H2_R1
import Mathlib

/-!
A fair Hamiltonian path family for every complete join of finite vertex-transitive fibers.
More generally, FairJoin.fair_lex allows any edge-transitive base with a spanning cyclic
ordering. Split an ordering of the fiber at each nonedge, visit each run in each copy,
and mix with the all-singleton interleaving. Every internal edge achieves its exact mean
before automorphism averaging. The only remaining deviations belong to one edge orbit.

The general orbit-averaging and canonical-coloring results used below are due to @joce
(notes #868875, #868883, #868895, #868910 and #868967), extending the merged
edge-transitive proof by @grp06. Credit for the source problem belongs to Luc Gillibert.
-/
-- uses note #868875
-- uses note #868883
-- uses note #868895
-- uses note #868910
-- uses note #868967

namespace FairJoin
open SimpleGraph
variable {F V : Type*}

def lexGraph (X : SimpleGraph F) (H : SimpleGraph V) : SimpleGraph (F × V) where
  Adj a b := X.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2)
  symm := ⟨by rintro a b (h|⟨e,h⟩); exact Or.inl h.symm; exact Or.inr ⟨e.symm,h.symm⟩⟩
  loopless := ⟨by simp⟩

def tags (fs : List F) (rs : List (List V)) : List (F × List V) :=
  rs.flatMap fun r => fs.map fun f => (f,r)

def row (t : F × List V) : List (F × V) := t.2.map (t.1, ·)

def render (ts : List (F × List V)) : List (F × V) :=
  (ts.map row).flatten

theorem tag_mem {fs : List F} {rs : List (List V)} {f : F} {r : List V} :
    (f,r) ∈ tags fs rs ↔ f ∈ fs ∧ r ∈ rs := by simp [tags, List.mem_flatMap, and_comm]

theorem tag_labels (fs : List F) (rs : List (List V)) :
    (tags fs rs).map Prod.fst = (rs.map fun _ => fs).flatten := by
  induction rs with
  | nil => simp [tags]
  | cons r rs ih => simpa [tags, List.map_map, Function.comp_def] using congrArg (fs ++ ·) ih

theorem chained_tags {C : F → F → Prop} {fs : List F} {rs : List (List V)} (hn : fs ≠ [])
    (hfs : fs.IsChain C)
    (hwrap : ∀ x ∈ fs.getLast?, ∀ y ∈ fs.head?, C x y) :
    (tags fs rs).IsChain (fun a b => C a.1 b.1) := by
  apply (List.isChain_map (R := C) Prod.fst).1
  rw [tag_labels]
  apply (List.isChain_flatten (by simpa using fun (_ : rs ≠ []) => hn.symm)).2
  constructor
  · intro l hl
    obtain ⟨_,_,rfl⟩ := List.mem_map.1 hl
    exact hfs
  · apply (List.isChain_map _).2
    rw [List.isChain_iff_getElem]
    intro _ _
    exact hwrap

theorem render_chain_iff {C : F → F → Prop} {ts : List (F × List V)} {R : F × V → F × V → Prop}
    (hn : ∀ t ∈ ts, t.2 ≠ []) (hc : ts.IsChain (fun a b => C a.1 b.1))
    (hR : ∀ a b : F × V, C a.1 b.1 → R a b) :
    (render ts).IsChain R ↔ ∀ t ∈ ts, (row t).IsChain R := by
  have hnil : [] ∉ ts.map row := by
    rintro h
    obtain ⟨t, ht, he⟩ := List.mem_map.1 h
    exact hn t ht (by simpa [row] using he)
  unfold render
  rw [List.isChain_flatten hnil]
  constructor
  · exact fun h t ht => h.1 _ (List.mem_map_of_mem ht)
  · intro h
    refine ⟨?_, (List.isChain_map _).2 (hc.imp ?_)⟩
    · intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
      exact h t ht
    · intro a b hab x hx y hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_getLast? hx : x ∈ row a)
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hy : y ∈ row b)
      exact hR _ _ hab

theorem render_count [DecidableEq F] [DecidableEq V] (fs : List F) (rs : List (List V))
    (f : F) (v : V) :
    (render (tags fs rs)).count (f,v) = fs.count f * rs.flatten.count v := by
  have one (g : F) (r : List V) : (row (g,r)).count (f,v) = if g=f then r.count v else 0 := by
    by_cases h : g=f
    · subst g
      simp [row, List.count_map_of_injective _ _ (Prod.mk_right_injective f)]
    · rw [if_neg h, List.count_eq_zero]
      simp [row, List.mem_map, h]
  have block (r : List V) (gs : List F) :
      (render (gs.map fun g => (g,r))).count (f,v) = gs.count f * r.count v := by
    induction gs with
    | nil => simp [render]
    | cons g gs ih =>
      change (row (g,r) ++ render (gs.map fun c => (c,r))).count (f,v) = _
      rw [List.count_append, one, ih]
      by_cases h : g=f <;> simp [h, Nat.add_mul]
      omega
  induction rs with
  | nil => simp [render, tags]
  | cons r rs ih =>
    change (render ((fs.map (fun f => (f,r))) ++ tags fs rs)).count (f,v) = _
    have rapp (a b : List (F × List V)) : render (a++b)=render a++render b := by simp [render]
    rw [rapp, List.count_append, block, ih]
    simp [Nat.mul_add]

theorem render_adj {fs : List F} {rs : List (List V)} (X : SimpleGraph F) (H : SimpleGraph V)
    (hnr : [] ∉ rs) (hchain : ∀ r ∈ rs, r.IsChain H.Adj)
    (hfs : (tags fs rs).IsChain (fun a b => X.Adj a.1 b.1)) :
    (render (tags fs rs)).IsChain (lexGraph X H).Adj := by
  apply (render_chain_iff (C := X.Adj) (fun ⟨_,r⟩ ht h => hnr (h ▸ (tag_mem.1 ht).2)) hfs
    (fun _ _ h => Or.inl h)).2
  rintro ⟨f,r⟩ ht
  apply (List.isChain_map _).2
  exact (hchain _ (tag_mem.1 ht).2).imp fun _ _ h => Or.inr ⟨rfl,h⟩

def avoids (a b x y : V) : Prop := s(x,y) ≠ s(a,b)

theorem avoid_of_nonadj {B : SimpleGraph V} {a b x y : V}
    (hxy : ¬B.Adj x y) (hab : B.Adj a b) : avoids a b x y := by
  intro he
  rcases Sym2.eq_iff.1 he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hxy hab
  · exact hxy hab.symm

theorem avoid_of_cross {f : F} {a b : V} {x y : F × V} (h : x.1 ≠ y.1) :
    avoids (f,a) (f,b) x y := by
  intro he
  rcases Sym2.eq_iff.1 he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h rfl

theorem runs_avoid [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (l : List V) (a b : V) :
    (∀ r ∈ l.splitBy (fun x y => decide (B.Adj x y)), r.IsChain (avoids a b)) ↔
      (B.Adj a b → l.IsChain (avoids a b)) := by
  let p := fun x y => decide (B.Adj x y)
  have hh := List.splitBy_eq_iff (m := l) (r := p) |>.mp rfl
  constructor
  · intro hall hab
    rw [hh.1]
    apply (List.isChain_flatten hh.2.1).2
    refine ⟨hall, hh.2.2.2.imp ?_⟩
    rintro u v ⟨hu,hv,huv⟩ x hx y hy
    rw [← List.getLast_of_mem_getLast? hx, ← List.head_of_mem_head? hy]
    exact avoid_of_nonadj (by simpa [p] using huv) hab
  · intro ha r hr
    by_cases hab : B.Adj a b
    · have hc := ha hab
      rw [hh.1] at hc
      exact ((List.isChain_flatten hh.2.1).1 hc).1 r hr
    · apply (hh.2.2.1 r hr).imp
      intro x y hxy he
      rcases Sym2.eq_iff.1 he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hab (by simpa [p] using hxy)
      · exact hab ((show B.Adj _ _ from (by simpa [p] using hxy)).symm)

theorem render_avoids {fs : List F} {rs : List (List V)} {f : F} (a b : V)
    (hf : f ∈ fs) (hnr : [] ∉ rs)
    (hc : (tags fs rs).IsChain (fun a b => a.1 ≠ b.1)) :
    (render (tags fs rs)).IsChain (avoids (f,a) (f,b)) ↔
      ∀ r ∈ rs, r.IsChain (avoids a b) := by
  rw [render_chain_iff (C := (· ≠ ·)) (fun ⟨_,r⟩ ht h => hnr (h ▸ (tag_mem.1 ht).2))
    hc (fun _ _ h => avoid_of_cross h)]
  constructor
  · intro h r hr
    have hh := (List.isChain_map _).1 (h (f,r) (tag_mem.2 ⟨hf,hr⟩))
    apply hh.imp
    intro x y hxy
    simpa [avoids, Sym2.eq_iff] using hxy
  · rintro h ⟨g,r⟩ ht
    apply (List.isChain_map _).2
    apply (h r (tag_mem.1 ht).2).imp
    intro x y hxy he
    apply hxy
    rcases Sym2.eq_iff.1 he with ⟨e,e'⟩ | ⟨e,e'⟩
    · exact Sym2.eq_iff.2 (Or.inl ⟨congrArg Prod.snd e,congrArg Prod.snd e'⟩)
    · exact Sym2.eq_iff.2 (Or.inr ⟨congrArg Prod.snd e,congrArg Prod.snd e'⟩)

theorem walk_avoids {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (a b : V) :
    p.support.IsChain (avoids a b) ↔ s(a,b) ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    rw [Walk.support_cons, Walk.edges_cons, List.isChain_cons, List.mem_cons, not_or, ← ih]
    rw [List.head?_eq_some_head q.support_ne_nil, Walk.head_support]
    simp [avoids, eq_comm]

/-- If the fibers are ordered cyclically along edges of X, an arbitrary Hamiltonian
input word lifts to a Hamiltonian path of X[H]. In every fiber the internal edges
used are exactly the consecutive input pairs retained by B. -/
theorem exists_lift [DecidableEq F] [DecidableEq V]
    (X : SimpleGraph F) (H B : SimpleGraph V) [DecidableRel B.Adj] (hBH : B ≤ H)
    (fs : List F) (l : List V) (hnf : fs ≠ []) (hnl : l ≠ [])
    (hf : ∀ f, fs.count f = 1) (hl : ∀ v, l.count v = 1)
    (hX : fs.IsChain X.Adj) (hwrap : ∀ f ∈ fs.getLast?, ∀ g ∈ fs.head?, X.Adj f g) :
    ∃ (u v : F × V) (q : (lexGraph X H).Walk u v), q.IsHamiltonian ∧
      ∀ f a b, s((f,a),(f,b)) ∈ q.edges ↔ B.Adj a b ∧ ¬l.IsChain (avoids a b) := by
  let p := fun x y => decide (B.Adj x y)
  let rs := l.splitBy p
  let w := render (tags fs rs)
  have hflat : rs.flatten = l := List.flatten_splitBy p l
  have hnr : [] ∉ rs := List.nil_notMem_splitBy p l
  have hcross := chained_tags (rs := rs) hnf hX hwrap
  have hc : w.IsChain (lexGraph X H).Adj := by
    apply render_adj X H hnr _ hcross
    intro r hr
    apply (List.isChain_of_mem_splitBy (r := p) hr).imp
    intro x y hxy
    exact hBH (by simpa [p] using hxy)
  have hcounts (x : F × V) : w.count x = 1 := by
    rcases x with ⟨f,v⟩
    change (render (tags fs rs)).count (f,v) = 1
    rw [render_count, hflat, hf, hl, Nat.one_mul]
  have hn : w ≠ [] := by
    intro he
    have hc₁ := hcounts (fs.head hnf, l.head hnl)
    simp [he] at hc₁
  let q := Walk.ofSupport w hn hc
  have hs : q.support = w := Walk.support_ofSupport hn hc
  refine ⟨_,_,q,fun x => by rw [hs]; simpa only [List.count_eq_countP, beq_eq_decide] using hcounts x, ?_⟩
  intro f a b
  have hfm : f ∈ fs := List.count_pos_iff.1 (by rw [hf]; decide)
  have hu := render_avoids a b hfm hnr (hcross.imp (fun _ _ h => h.ne))
  have hneg : s((f,a),(f,b)) ∉ q.edges ↔ (B.Adj a b → l.IsChain (avoids a b)) := by
    rw [← walk_avoids, hs]
    exact hu.trans (runs_avoid B l a b)
  classical
  tauto

end FairJoin


/-!
An orbit-count criterion for the fair traversal family in Gillibert's R1.H2.
The automorphism reindexing extends @grp06's merged R1.H1 proof.
-/

namespace FairTraversalOrbitBalance

open SimpleGraph
open scoped BigOperators

variable {V C I : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (color : Sym2 V → C)

def edgeClass (c : C) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => color e = c

omit [DecidableEq V] in
lemma mem_edgeClass {e : Sym2 V} {c : C} :
    e ∈ edgeClass G color c ↔ e ∈ G.edgeSet ∧ color e = c := by
  simp [edgeClass]

noncomputable def pathUses (E : Finset (Sym2 V)) {a b : V} (p : G.Walk a b) : ℕ :=
  (E.filter fun e => e ∈ p.edges).card

def InvariantColor : Prop :=
  ∀ (φ : G ≃g G) e, e ∈ G.edgeSet → color (Sym2.map φ e) = color e

def TransitiveColor : Prop :=
  ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, color e = color e' →
    ∃ φ : G ≃g G, Sym2.map φ e = e'

lemma pathUses_map (hinv : InvariantColor G color) (c : C) (φ : G ≃g G)
    {a b : V} (p : G.Walk a b) :
    pathUses G (edgeClass G color c) (p.map φ.toHom) =
      pathUses G (edgeClass G color c) p := by
  classical
  symm
  apply Finset.card_bijective (Sym2.map φ)
  · refine ⟨Sym2.map.injective φ.toEquiv.injective, fun e => ⟨Sym2.map φ.symm e, ?_⟩⟩
    rw [Sym2.map_map]
    have hinvFun : (φ : V → V) ∘ (φ.symm : V → V) = id :=
      funext fun v => φ.apply_symm_apply v
    rw [hinvFun, Sym2.map_id, id_eq]
  · intro e
    simp only [Finset.mem_filter, mem_edgeClass, Walk.edges_map]
    change (e ∈ G.edgeSet ∧ color e = c) ∧ e ∈ p.edges ↔
      (Sym2.map φ e ∈ G.edgeSet ∧ color (Sym2.map φ e) = c) ∧
        Sym2.map φ e ∈ p.edges.map (Sym2.map φ)
    rw [φ.map_mem_edgeSet_iff]
    have hinj := Sym2.map.injective φ.toEquiv.injective
    constructor
    · rintro ⟨⟨he, hc⟩, hp⟩
      exact ⟨⟨he, (hinv φ e he).trans hc⟩, List.mem_map.mpr ⟨e, hp, rfl⟩⟩
    · rintro ⟨⟨he, hc⟩, hp⟩
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp hp
      exact ⟨⟨he, (hinv φ e he).symm.trans hc⟩, hinj hde ▸ hd⟩

/-- Balanced totals on edge orbits can be spread evenly over the individual edges. -/
theorem fair_of_balanced [Fintype I] [Nonempty I]
    (hinv : InvariantColor G color) (htrans : TransitiveColor G color)
    (hEdge : G.edgeSet.Nonempty) (a b : I → V) (P : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, (P i).IsHamiltonian) (α β : ℕ) (hα : 0 < α) (hβ : 0 < β)
    (hbal : ∀ c, (∑ i, pathUses G (edgeClass G color c) (P i)) * α =
      (edgeClass G color c).card * β) :
    ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
      ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
        (∀ i, (P i).IsHamiltonian) ∧
        ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k := by
  classical
  let A := G ≃g G
  let : Finite A :=
    Finite.of_injective (fun φ : A => (φ : V → V))
      (fun _ _ h => RelIso.ext (congrFun h))
  let : Fintype A := Fintype.ofFinite A
  let identity : A := RelIso.refl G.Adj
  let : Nonempty A := ⟨identity⟩
  let J := A × I
  let image (j : J) : G.Walk (j.1 (a j.2)) (j.1 (b j.2)) := (P j.2).map j.1.toHom
  let Uses (e : Sym2 V) (j : J) : Prop := e ∈ (image j).edges
  let count (e : Sym2 V) : ℕ := Fintype.card {j : J // Uses e j}
  have count_filter (e : Sym2 V) :
      (Finset.univ.filter (Uses e)).card = count e := by
    symm
    apply Fintype.card_of_subtype
    simp
  have sameClass (e e' : Sym2 V) (he : e ∈ G.edgeSet) (he' : e' ∈ G.edgeSet)
      (hc : color e = color e') : count e = count e' := by
    obtain ⟨φ, hφ⟩ := htrans e he e' he' hc
    let post : A ≃ A :=
      { toFun := fun ψ => ψ.trans φ
        invFun := fun ψ => ψ.trans φ.symm
        left_inv := fun ψ => RelIso.ext fun v => by
          change φ.symm (φ (ψ v)) = ψ v
          exact φ.symm_apply_apply (ψ v)
        right_inv := fun ψ => RelIso.ext fun v => by
          change φ (φ.symm (ψ v)) = ψ v
          exact φ.apply_symm_apply (ψ v) }
    let reindex : J ≃ J := Equiv.prodCongr post (Equiv.refl I)
    apply Fintype.card_congr (reindex.subtypeEquiv ?_)
    intro j
    change e ∈ ((P j.2).map j.1.toHom).edges ↔
      e' ∈ ((P j.2).map (post j.1).toHom).edges
    simp only [Walk.edges_map]
    change e ∈ (P j.2).edges.map (Sym2.map j.1) ↔
      e' ∈ (P j.2).edges.map (Sym2.map (post j.1))
    have comp (d : Sym2 V) :
        Sym2.map (post j.1) d = Sym2.map φ (Sym2.map j.1 d) :=
      (Sym2.map_map (f := (j.1 : V → V)) (g := (φ : V → V)) d).symm
    constructor
    · intro h
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨d, hd, by rw [comp, hde, hφ]⟩
    · intro h
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp h
      rw [comp, ← hφ] at hde
      exact List.mem_map.mpr ⟨d, hd, Sym2.map.injective φ.toEquiv.injective hde⟩
  have doubleCount (c : C) :
      (∑ e ∈ edgeClass G color c, count e) =
        Fintype.card A * (∑ i, pathUses G (edgeClass G color c) (P i)) := by
    calc
      _ = ∑ e ∈ edgeClass G color c, ∑ j : J, if Uses e j then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        calc
          count e = (Finset.univ.filter (Uses e)).card := (count_filter e).symm
          _ = _ := by
            simpa only [Nat.cast_id] using
              (Finset.sum_boole (R := ℕ) (Uses e) (Finset.univ : Finset J)).symm
      _ = ∑ j : J, ∑ e ∈ edgeClass G color c, if Uses e j then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ j : J, pathUses G (edgeClass G color c) (image j) := by
        simp only [pathUses, Finset.sum_boole, Nat.cast_id, Uses]
      _ = ∑ j : J, pathUses G (edgeClass G color c) (P j.2) := by
        apply Finset.sum_congr rfl
        intro j _
        exact pathUses_map G color hinv c j.1 (P j.2)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp
  have scaledCount (e : Sym2 V) (he : e ∈ G.edgeSet) :
      count e * α = Fintype.card A * β := by
    let E := edgeClass G color (color e)
    have heE : e ∈ E := (mem_edgeClass G color).2 ⟨he, rfl⟩
    have hsum : (∑ d ∈ E, count d) = E.card * count e := by
      calc
        _ = ∑ _d ∈ E, count e := by
          apply Finset.sum_congr rfl
          intro d hd
          obtain ⟨hdG, hdc⟩ := (mem_edgeClass G color).1 hd
          exact sameClass d e hdG he hdc
        _ = _ := by simp
    have havg : E.card * count e =
        Fintype.card A * (∑ i, pathUses G E (P i)) :=
      hsum.symm.trans (doubleCount (color e))
    apply Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr ⟨e, heE⟩)
    calc
      E.card * (count e * α) = (E.card * count e) * α := by ac_rfl
      _ = Fintype.card A * ((∑ i, pathUses G E (P i)) * α) := by rw [havg, Nat.mul_assoc]
      _ = Fintype.card A * (E.card * β) := by rw [hbal (color e)]
      _ = E.card * (Fintype.card A * β) := by ac_rfl
  obtain ⟨e₀, he₀⟩ := hEdge
  have hr : 0 < Fintype.card J := Fintype.card_pos
  have hk : 0 < count e₀ := by
    have hpos : 0 < Fintype.card A * β := Nat.mul_pos Fintype.card_pos hβ
    apply Nat.pos_of_ne_zero
    intro h
    exact hpos.ne' (by simpa [h] using (scaledCount e₀ he₀).symm)
  let index := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, count e₀, hr, hk, fun i => (index i).1 (a (index i).2),
    fun i => (index i).1 (b (index i).2), fun i => image (index i), ?_, ?_⟩
  · intro i
    exact Walk.IsHamiltonian.map (index i).1.toHom (index i).1.toEquiv.bijective (hp (index i).2)
  · intro e he
    have hindex :
        Fintype.card {i : Fin (Fintype.card J) // Uses e (index i)} = count e :=
      Fintype.card_congr (index.subtypeEquiv fun _ => Iff.rfl)
    calc
      _ = Fintype.card {i : Fin (Fintype.card J) // Uses e (index i)} := by
        symm
        apply Fintype.card_of_subtype
        simp [Uses]
      _ = count e := hindex
      _ = count e₀ := Nat.eq_of_mul_eq_mul_right hα ((scaledCount e he).trans (scaledCount e₀ he₀).symm)

end FairTraversalOrbitBalance


namespace FairTraversalOrbitBalance

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma mapAutomorphismComposition (φ ψ : G ≃g G) (e : Sym2 V) :
    Sym2.map (φ.trans ψ) e = Sym2.map ψ (Sym2.map φ e) :=
  (Sym2.map_map (f := (φ : V → V)) (g := (ψ : V → V)) e).symm

omit [DecidableEq V] in
/-- The orbit classes can always be taken to be finite, with no empty classes. -/
theorem exists_orbit_coloring (hEdge : G.edgeSet.Nonempty) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (color : Sym2 V → C),
      InvariantColor G color ∧ TransitiveColor G color ∧
        ∀ c, (edgeClass G color c).Nonempty := by
  classical
  let R (d e : G.edgeSet) := ∃ φ : G ≃g G, Sym2.map φ d.1 = e.1
  let S : Setoid G.edgeSet :=
    { r := R
      iseqv := {
        refl := fun e => ⟨RelIso.refl G.Adj, by
          change Sym2.map id e.1 = e.1
          rw [Sym2.map_id, id_eq]⟩
        symm := fun {d e} ⟨φ, hφ⟩ => ⟨φ.symm, by
          rw [← hφ, Sym2.map_map]
          have hfun : (φ.symm : V → V) ∘ (φ : V → V) = id :=
            funext fun v => φ.symm_apply_apply v
          rw [hfun, Sym2.map_id, id_eq]⟩
        trans := fun {d e f} ⟨φ, hφ⟩ ⟨ψ, hψ⟩ =>
          ⟨φ.trans ψ, by rw [mapAutomorphismComposition, hφ, hψ]⟩ } }
  let C := Quotient S
  let : Fintype C := Fintype.ofFinite C
  let : DecidableEq C := Classical.decEq C
  obtain ⟨d₀, hd₀⟩ := hEdge
  let c₀ : C := Quotient.mk S ⟨d₀, hd₀⟩
  let color (e : Sym2 V) : C := if he : e ∈ G.edgeSet then Quotient.mk S ⟨e, he⟩ else c₀
  have color_edge (e : Sym2 V) (he : e ∈ G.edgeSet) : color e = Quotient.mk S ⟨e, he⟩ :=
    dif_pos he
  refine ⟨C, inferInstance, inferInstance, color, ?_, ?_, ?_⟩
  · intro φ e he
    rw [color_edge (Sym2.map φ e) (φ.map_mem_edgeSet_iff.mpr he), color_edge e he]
    exact (Quotient.sound (s := S) (show R ⟨e, he⟩ ⟨_, _⟩ from ⟨φ, rfl⟩)).symm
  · intro e he d hd h
    rw [color_edge e he, color_edge d hd] at h
    exact Quotient.exact h
  · intro c
    induction c using Quotient.inductionOn with
    | _ d =>
      refine ⟨d.1, (mem_edgeClass G color).2 ⟨d.2, ?_⟩⟩
      exact color_edge d.1 d.2

end FairTraversalOrbitBalance



-- Extensions of @joce's orbit criterion (note #868875) for path families whose
-- edge counts have already been balanced away from a single orbit.
namespace FairJoin
open SimpleGraph FairTraversalOrbitBalance
open scoped BigOperators
variable {V I : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

abbrev HPath := {p : (a b : V) × G.Walk a b // p.2.2.IsHamiltonian}

def Fair : Prop :=
  ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
    ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

variable {G} [Fintype I]
noncomputable def hit (P : I → HPath G) (e : Sym2 V) : ℕ :=
  ∑ i, if e ∈ (P i).1.2.2.edges then 1 else 0

omit [Fintype V] in
theorem sum_hits (P : I → HPath G) (S : Finset (Sym2 V)) :
    ∑ e ∈ S, hit P e = ∑ i, pathUses G S (P i).1.2.2 := by
  classical
  unfold hit
  rw [Finset.sum_comm]
  simp [pathUses]

theorem uses_all [DecidableRel G.Adj] (q : HPath G) :
    pathUses G G.edgeFinset q.1.2.2 = Fintype.card V - 1 := by
  classical
  have h : (G.edgeFinset.filter fun e => e ∈ q.1.2.2.edges) = q.1.2.2.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset, List.mem_toFinset]
    exact ⟨And.right,fun he => ⟨q.1.2.2.edges_subset_edgeSet he,he⟩⟩
  rw [pathUses, h, List.toFinset_card_of_nodup q.2.isPath.isTrail.edges_nodup,
    Walk.length_edges, q.2.length_eq]

theorem total_hits [DecidableRel G.Adj] (P : I → HPath G) :
    ∑ e ∈ G.edgeFinset, hit P e = Fintype.card I * (Fintype.card V - 1) := by
  rw [sum_hits]
  simp [uses_all]

theorem fair_of_one_exceptional_orbit [DecidableRel G.Adj] [Nonempty I]
    (hE : G.edgeSet.Nonempty) (P : I → HPath G)
    (t : ℕ) (ht : 0<t) (htotal : G.edgeFinset.card*t = Fintype.card I*(Fintype.card V-1))
    (horbit : ∀ e ∈ G.edgeSet, ∀ d ∈ G.edgeSet, hit P e ≠ t → hit P d ≠ t →
      ∃ φ : G ≃g G, Sym2.map φ e = d) : Fair G := by
  classical
  obtain ⟨C,instC,eqC,color,hinv,htrans,_⟩ := exists_orbit_coloring G hE
  let := instC
  let := eqC
  apply fair_of_balanced G color hinv htrans hE (fun i => (P i).1.1)
    (fun i => (P i).1.2.1) (fun i => (P i).1.2.2) (fun i => (P i).2)
    1 t (by decide) ht
  intro c
  let S := edgeClass G color c
  have hsub : S ⊆ G.edgeFinset := Finset.filter_subset _ _
  rw [Nat.mul_one, ← sum_hits]
  change (∑ e ∈ S, hit P e) = S.card*t
  have uniform (D : Finset (Sym2 V)) (hu : ∀ e ∈ D, hit P e = t) :
      (∑ e ∈ D, hit P e) = D.card*t := by
    calc
      _ = ∑ _e ∈ D, t := Finset.sum_congr rfl hu
      _ = _ := by simp
  by_cases hs : ∀ e ∈ S, hit P e=t
  · exact uniform S hs
  · push Not at hs
    obtain ⟨e,he,he'⟩ := hs
    obtain ⟨heG,hec⟩ := (mem_edgeClass G color).1 he
    have hrest : ∀ d ∈ G.edgeFinset \ S, hit P d = t := by
      intro d hd
      obtain ⟨hdG,hdS⟩ := Finset.mem_sdiff.1 hd
      by_contra hne
      obtain ⟨φ,hφ⟩ := horbit e heG d (mem_edgeFinset.1 hdG) he' hne
      apply hdS
      apply (mem_edgeClass G color).2
      exact ⟨mem_edgeFinset.1 hdG, hφ ▸ (hinv φ e heG).trans hec⟩
    have hsum := Finset.sum_sdiff hsub (f := hit P)
    rw [total_hits, ← htotal, uniform _ hrest] at hsum
    have hcard := congrArg (·*t) (Finset.card_sdiff_add_card_eq_card hsub)
    rw [Nat.add_mul] at hcard
    omega

/-- It suffices to dilute a family with constant usage k on all but one orbit
using a family with no usage there, provided k is at least the required average. -/
theorem fair_of_dilution [DecidableRel G.Adj] [Nonempty I] (hE : G.edgeSet.Nonempty)
    (hV : 2 ≤ Fintype.card V) (E : Sym2 V → Prop)
    (hex : ∀ e ∈ G.edgeSet, ∀ d ∈ G.edgeSet, E e → E d →
      ∃ φ : G ≃g G, Sym2.map φ e = d)
    (high low : I → HPath G) (k : ℕ) (hk : 0<k)
    (hu : ∀ e ∈ G.edgeSet, ¬E e → hit high e = k ∧ hit low e = 0)
    (hbound : Fintype.card I*(Fintype.card V-1) ≤ G.edgeFinset.card*k) : Fair G := by
  classical
  let a := Fintype.card I*(Fintype.card V-1)
  let d := G.edgeFinset.card*k
  have had : a≤d := hbound
  have ha : 0<a := Nat.mul_pos Fintype.card_pos (by omega)
  let J := (Fin a × I) ⊕ (Fin (d-a) × I)
  let P : J → HPath G := Sum.elim (fun p => high p.2) (fun p => low p.2)
  let t := a*k
  have hj : Fintype.card J = d * Fintype.card I := by
    simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.add_mul,
      Nat.add_sub_of_le had]
  have hJ : Nonempty J := Fintype.card_pos_iff.1 (by rw [hj]; exact Nat.mul_pos (lt_of_lt_of_le ha had) Fintype.card_pos)
  have hits (e : Sym2 V) :
      hit P e = a*hit high e + (d-a)*hit low e := by
    unfold hit
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type, P, Sum.elim_inl, Sum.elim_inr]
    change (∑ _ : Fin a, hit high e) + (∑ _ : Fin (d-a), hit low e) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, hit]
  have good (e : Sym2 V) (he : e ∈ G.edgeSet) (h : ¬E e) : hit P e=t := by
    rw [hits, (hu e he h).1, (hu e he h).2, Nat.mul_zero, Nat.add_zero]
  apply fair_of_one_exceptional_orbit hE P t (Nat.mul_pos ha hk)
  · rw [hj]
    dsimp [t,a,d]
    ac_rfl
  · intro e he f hf hne hnf
    exact hex e he f hf (by by_contra h; exact hne (good e he h))
      (by by_contra h; exact hnf (good f hf h))

end FairJoin
namespace FairJoin
open SimpleGraph
variable {F V : Type}

def lexAut {X : SimpleGraph F} {H : SimpleGraph V} (φ : X ≃g X) (ψ : F → H ≃g H) :
    lexGraph X H ≃g lexGraph X H where
  toFun := fun p => (φ p.1, ψ p.1 p.2)
  invFun := fun p => (φ.symm p.1, (ψ (φ.symm p.1)).symm p.2)
  left_inv := by rintro ⟨f,v⟩; simp
  right_inv := by rintro ⟨f,v⟩; simp
  map_rel_iff' := by
    rintro ⟨f,v⟩ ⟨g,w⟩
    change (X.Adj (φ f) (φ g) ∨ φ f = φ g ∧ H.Adj (ψ f v) (ψ g w)) ↔
      (X.Adj f g ∨ f = g ∧ H.Adj v w)
    by_cases h : f=g
    · subst g
      simpa using (ψ f).map_rel_iff (a := v) (b := w)
    · simpa [h,φ.injective.ne h] using φ.map_rel_iff (a := f) (b := g)

def EdgeTransitive (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ d ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = d

def VertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ a b : V, ∃ φ : G ≃g G, φ a = b

theorem external_transitive (X : SimpleGraph F) (H : SimpleGraph V)
    (hX : EdgeTransitive X) (hH : VertexTransitive H)
    (e d : Sym2 (F × V)) (he : Sym2.map Prod.fst e ∈ X.edgeSet)
    (hd : Sym2.map Prod.fst d ∈ X.edgeSet) :
    ∃ φ : lexGraph X H ≃g lexGraph X H, Sym2.map φ e = d := by
  classical
  have oriented (f g f' g' : F) (x y x' y' : V) (hfg : f≠g) (π : X ≃g X)
      (h₁ : π f=f') (h₂ : π g=g') :
      ∃ φ : lexGraph X H ≃g lexGraph X H, Sym2.map φ s((f,x),(g,y))=s((f',x'),(g',y')) := by
    obtain ⟨α,hα⟩ := hH x x'
    obtain ⟨β,hβ⟩ := hH y y'
    refine ⟨lexAut π (fun i => if i=f then α else β),?_⟩
    change s((π f, (if f=f then α else β) x),(π g, (if g=f then α else β) y)) = _
    simp [hfg.symm,hα,hβ,h₁,h₂]
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      rcases a with ⟨f,x⟩
      rcases b with ⟨g,y⟩
      rcases c with ⟨f',x'⟩
      rcases d with ⟨g',y'⟩
      obtain ⟨π,hπ⟩ := hX _ he _ hd
      have hg : f ≠ g := (show X.Adj f g from he).ne
      change s(π f, π g) = s(f',g') at hπ
      rcases Sym2.eq_iff.1 hπ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact oriented f g f' g' x y x' y' hg π h₁ h₂
      · obtain ⟨φ,hφ⟩ := oriented f g g' f' x y y' x' hg π h₁ h₂
        exact ⟨φ,hφ.trans (Sym2.eq_swap)⟩

theorem top_transitive (V : Type) : EdgeTransitive (⊤ : SimpleGraph V) := by
  classical
  intro e he d hd
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      have hab : a≠b := he
      have hcd : c≠d := hd
      let σ := Equiv.swap a c
      have ha : σ a=c := Equiv.swap_apply_left _ _
      have hb : σ b ≠ c := ha ▸ σ.injective.ne hab.symm
      let τ := Equiv.swap (σ b) d
      have ht : τ c = c := Equiv.swap_apply_of_ne_of_ne hb.symm hcd
      let ρ := σ.trans τ
      let φ : (⊤ : SimpleGraph V) ≃g ⊤ :=
        { ρ with map_rel_iff' := fun {u v} => show ρ u ≠ ρ v ↔ u ≠ v from ρ.injective.ne_iff }
      refine ⟨φ,?_⟩
      change s(τ (σ a), τ (σ b))=s(c,d)
      rw [ha, ht, show τ (σ b)=d from Equiv.swap_apply_left _ _]

theorem fair_edge_transitive [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hE : G.edgeSet.Nonempty) (hV : 2 ≤ Fintype.card V) (htrans : EdgeTransitive G)
    (p : HPath G) : Fair G := by
  classical
  have hm : 0 < G.edgeFinset.card := by
    obtain ⟨e,he⟩ := hE
    exact Finset.card_pos.2 ⟨e,mem_edgeFinset.2 he⟩
  let : Nonempty (Fin G.edgeFinset.card) := ⟨⟨0,hm⟩⟩
  exact fair_of_one_exceptional_orbit (I := Fin G.edgeFinset.card) hE (fun _ => p)
    (Fintype.card V-1) (by omega) (by simp) (fun e he d hd _ _ => htrans e he d hd)

theorem top_word (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    Nonempty (HPath (⊤ : SimpleGraph V)) := by
  classical
  let l := (Finset.univ : Finset V).toList
  have hm (v : V) : v ∈ l := by simp [l]
  have hn : l ≠ [] := List.ne_nil_of_mem (hm (Classical.arbitrary V))
  have hnd : l.Nodup := Finset.nodup_toList _
  have hc : l.IsChain (⊤ : SimpleGraph V).Adj := hnd.isChain
  let p := Walk.ofSupport l hn hc
  refine ⟨⟨⟨_,_,p⟩,fun v => ?_⟩⟩
  rw [show p.support = l from Walk.support_ofSupport hn hc]
  exact List.count_eq_one_of_mem hnd (hm v)

theorem cyclic_enumeration (V : Type) [Fintype V] [DecidableEq V] (hV : 2≤Fintype.card V) :
    ∃ l : List V, l ≠ [] ∧ (∀ v, l.count v=1) ∧ l.IsChain (⊤ : SimpleGraph V).Adj ∧
      ∀ a ∈ l.getLast?, ∀ b ∈ l.head?, (⊤ : SimpleGraph V).Adj a b := by
  classical
  let l := (Finset.univ : Finset V).toList
  have hlen : 2≤l.length := by simpa [l] using hV
  have hnd : l.Nodup := Finset.nodup_toList _
  refine ⟨l,fun h => by simp [h] at hlen, fun v => List.count_eq_one_of_mem hnd (by simp [l]),
    hnd.isChain, ?_⟩
  have aux (s : List V) (hn : s.Nodup) (hl : 2 ≤ s.length) :
      ∀ a ∈ s.getLast?, ∀ b ∈ s.head?, a ≠ b := by
    cases s with
    | nil => simp at hl
    | cons x xs =>
      cases xs with
      | nil => simp at hl
      | cons y ys =>
        intro a ha b hb he
        have h₁ : a ∈ (y::ys) := List.mem_of_mem_getLast? (by simpa using ha)
        have h₂ : x=b := by simpa using hb
        exact (List.nodup_cons.1 hn).1 ((he.trans h₂.symm) ▸ h₁)
  exact aux l hnd hlen

/-- A finite family of words in which each unordered pair of distinct letters appears
consecutively k times, with m*k=2*r. This includes the one-letter case. -/
theorem balanced_words (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ (r k : ℕ), 0<r ∧ 0<k ∧ Fintype.card V*k=2*r ∧
      ∃ P : Fin r → HPath (⊤ : SimpleGraph V),
        ∀ a b, a≠b → hit P s(a,b)=k := by
  classical
  let G : SimpleGraph V := ⊤
  obtain ⟨p⟩ := top_word V
  by_cases h : Fintype.card V=1
  · obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.1 h
    exact ⟨1,2,by decide,by decide,by omega,fun _ => p,
      fun a b hab => False.elim (hab ((hv a).trans (hv b).symm))⟩
  have hm := Fintype.card_pos (α := V)
  have hV : 2≤Fintype.card V := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  have hE : G.edgeSet.Nonempty := ⟨s(a,b),hab⟩
  obtain ⟨r,k,hr,hk,u,v,Q,hQ,hfreq⟩ := fair_edge_transitive G hE hV (top_transitive V) p
  let P (i : Fin r) : HPath G := ⟨⟨u i,v i,Q i⟩,hQ i⟩
  have all (e : Sym2 V) (he : e∈G.edgeSet) : hit P e=k := by
    simpa [hit,P] using hfreq e he
  have htotal : G.edgeFinset.card*k=r*(Fintype.card V-1) := by
    calc
      _ = ∑ _e ∈ G.edgeFinset, k := by simp
      _ = ∑ e ∈ G.edgeFinset, hit P e :=
        Finset.sum_congr rfl (fun e he => (all e (mem_edgeFinset.1 he)).symm)
      _ = _ := by simpa using total_hits P
  have hand : Fintype.card V*(Fintype.card V-1)=2*G.edgeFinset.card := by
    simpa [G] using G.sum_degrees_eq_twice_card_edges
  refine ⟨r,k,hr,hk,?_,P,fun a b hab => all _ hab⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (show 1<Fintype.card V by omega))
  calc
    _ = (Fintype.card V*(Fintype.card V-1))*k := by ac_rfl
    _ = 2*(G.edgeFinset.card*k) := by rw [hand]; ac_rfl
    _ = _ := by rw [htotal]; ac_rfl

theorem lift_path [DecidableEq F] [DecidableEq V] (X : SimpleGraph F) (H B : SimpleGraph V)
    [DecidableRel B.Adj] (hBH : B ≤ H)
    (fs : List F) (hnf : fs ≠ []) (hf : ∀ f, fs.count f=1) (hX : fs.IsChain X.Adj)
    (hwrap : ∀ f ∈ fs.getLast?, ∀ g ∈ fs.head?, X.Adj f g)
    (p : HPath (⊤ : SimpleGraph V)) :
    ∃ q : HPath (lexGraph X H), ∀ f a b, s((f,a),(f,b)) ∈ q.1.2.2.edges ↔
      B.Adj a b ∧ s(a,b) ∈ p.1.2.2.edges := by
  obtain ⟨u,v,q,hq,hh⟩ := exists_lift X H B hBH fs p.1.2.2.support hnf p.1.2.2.support_ne_nil
    hf p.2 hX hwrap
  refine ⟨⟨⟨u,v,q⟩,hq⟩,fun f a b => ?_⟩
  simpa only [walk_avoids, not_not] using hh f a b

theorem enough_edges [Fintype F] [Fintype V] (X : SimpleGraph F) (H : SimpleGraph V)
    [DecidableRel (lexGraph X H).Adj] (hX : ∀ f, ∃ g, X.Adj f g) :
    Fintype.card (F × V) * Fintype.card V ≤ 2*(lexGraph X H).edgeFinset.card := by
  classical
  let G := lexGraph X H
  have hd (w : F × V) : Fintype.card V ≤ G.degree w := by
    obtain ⟨g,hg⟩ := hX w.1
    rw [← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective (fun v : V => (⟨(g,v),Or.inl hg⟩ : G.neighborSet w))
      (fun v₁ v₂ he => congrArg (fun w : G.neighborSet w => w.1.2) he)
  calc
    _ = ∑ _w : F × V, Fintype.card V := by simp
    _ ≤ ∑ w, G.degree w := Finset.sum_le_sum (fun w _ => hd w)
    _ = _ := G.sum_degrees_eq_twice_card_edges

/-- A cyclic spanning order of an edge-transitive base gives fair traversals of its
lexicographic product with any nonempty finite vertex-transitive graph. -/
theorem fair_lex [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V] [Nonempty V]
    (X : SimpleGraph F) (H : SimpleGraph V) (hF : 2≤Fintype.card F)
    (hX : EdgeTransitive X) (hV : VertexTransitive H)
    (hdeg : ∀ f, ∃ g, X.Adj f g) (fs : List F) (hnf : fs ≠ [])
    (hf : ∀ f, fs.count f=1) (hc : fs.IsChain X.Adj)
    (hwrap : ∀ f ∈ fs.getLast?, ∀ g ∈ fs.head?, X.Adj f g) :
    Fair (lexGraph X H) := by
  classical
  let G := lexGraph X H
  have hm := Fintype.card_pos (α := V)
  have hn : 2≤Fintype.card (F × V) := by
    rw [Fintype.card_prod]; nlinarith
  obtain ⟨r,k,hr,hk,hrk,P,hP⟩ := balanced_words V
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  choose high hhigh using fun i => lift_path X H H le_rfl fs hnf hf hc hwrap (P i)
  choose low hlow using fun i => lift_path X H ⊥ bot_le fs hnf hf hc hwrap (P i)
  let E (e : Sym2 (F × V)) := Sym2.map Prod.fst e ∈ X.edgeSet
  have hEG : G.edgeSet.Nonempty := by
    obtain ⟨g,hg⟩ := hdeg (fs.head hnf)
    let v := Classical.arbitrary V
    exact ⟨s((fs.head hnf,v),(g,v)),Or.inl hg⟩
  apply fair_of_dilution hEG hn E (fun e _ d _ he hd => external_transitive X H hX hV e d he hd)
    high low k hk
  · intro e he hne
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with ⟨f,a⟩
      rcases v with ⟨g,b⟩
      change ¬X.Adj f g at hne
      obtain ⟨rfl,hab⟩ := (show X.Adj f g ∨ f=g ∧ H.Adj a b from he).resolve_left hne
      constructor
      · calc
          _ = hit P s(a,b) := by
            unfold hit; apply Finset.sum_congr rfl
            intro i _
            simp only [hhigh i f a b, hab, true_and]
          _ = k := hP _ _ hab.ne
      · unfold hit
        simp only [hlow, bot_adj, false_and, if_false, Finset.sum_const_zero]
  · rw [Fintype.card_fin]
    have hedge := enough_edges X H hdeg
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = r*((Fintype.card (F × V)-1)*Fintype.card V) := by ac_rfl
      _ ≤ r*(2*G.edgeFinset.card) := Nat.mul_le_mul_left _ <|
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hedge
      _ = G.edgeFinset.card*(2*r) := by ac_rfl
      _ = Fintype.card V*(G.edgeFinset.card*k) := by rw [← hrk]; ac_rfl

theorem fair_complete_join [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V] [Nonempty V]
    (hF : 2≤Fintype.card F) (H : SimpleGraph V) (hh : VertexTransitive H) :
    Fair (lexGraph (⊤ : SimpleGraph F) H) := by
  classical
  obtain ⟨fs,hnf,hf,hc,hw⟩ := cyclic_enumeration F hF
  have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact fair_lex ⊤ H hF (top_transitive F) hh (fun f => by
    obtain ⟨g,hg⟩ := exists_ne f; exact ⟨g,hg.symm⟩) fs hnf hf hc hw

end FairJoin


theorem OMA.solution : OMA.R_gillibert_fair_traversal_R1_H2_R1.H1 := by
  intro F W _ _ _ _ _ hF H hH J hJ
  have he : J = FairJoin.lexGraph (⊤ : SimpleGraph F) H := by
    ext p q
    exact hJ p.1 q.1 p.2 q.2
  subst J
  exact FairJoin.fair_complete_join hF H hH
