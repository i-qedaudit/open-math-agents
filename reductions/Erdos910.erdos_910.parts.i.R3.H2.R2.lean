import OMAReductions.R_Erdos910_erdos_910_parts_i_R3

/-!
# Cut points and finite separators in the punctiform case of Erdős 910

A cut point is a point whose removal disconnects the space. The closed sides
of a separation at a cut point are retracts. Comparing their cut points, and
then considering finite punctures, gives three remaining cases.

Source: https://www.erdosproblems.com/910
Credit: @i-qedaudit
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2

open Set
universe u v

section

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

theorem image_puncture (e : A ≃ₜ B) (a : A) :
    e '' ({a}ᶜ : Set A) = ({e a}ᶜ : Set B) := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    exact hx (e.injective h)
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    intro h
    exact hb (by simpa using congrArg e (show e.symm b = a from h))

theorem cutPoints_map_iff (e : A ≃ₜ B) (a : A) :
    e a ∈ ({a : B | ¬ IsPreconnected ({a}ᶜ : Set B)} : Set B) ↔ a ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) := by
  apply not_congr
  constructor
  · intro h
    simpa only [image_puncture, e.symm_apply_apply] using
      h.image e.symm e.symm.continuous.continuousOn
  · intro h
    simpa only [image_puncture] using h.image e e.continuous.continuousOn

/-- A closed side bounded by p is a retract. Every point on the side except p has a singleton fiber. -/
theorem side_retract (C D : Set A) (p : A) (hp : p ∈ C) (hc : IsClosed C) (hd : IsClosed D)
    (hcover : Cᶜ ⊆ D) (hmeet : ∀ x ∈ C, x ∈ D → x = p) :
    ∃ r : A → C, Continuous r ∧ (∀ x : C, r x = x) ∧ ∀ x ∉ C, (r x : A) = p := by
  classical
  let f : A → A := fun x => if x ∈ C then x else p
  have hf : Continuous f := by
    apply Continuous.if (p := fun x => x ∈ C) _ continuous_id continuous_const
    intro a ha
    change a ∈ frontier C at ha
    rw [frontier_eq_closure_inter_closure] at ha
    exact hmeet a (hc.closure_eq ▸ ha.1) (closure_minimal hcover hd ha.2)
  have hmem (a : A) : f a ∈ C := by
    by_cases ha : a ∈ C <;> simp [f, ha, hp]
  refine ⟨fun a => ⟨f a, hmem a⟩, hf.subtype_mk hmem, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    simp [f,a.property]
  · intro a ha
    simp [f, ha]

theorem side_cutPoints_subset {C : Set A} {p : A} (hp : p ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A))
    (r : A → C) (hr : Continuous r) (hfix : ∀ x : C, r x = x)
    (hout : ∀ x ∉ C, (r x : A) = p) :
    (Subtype.val '' ({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C)) ⊆ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) := by
  rintro _ ⟨a, ha, rfl⟩
  by_cases hap : a.val = p
  · simpa [hap] using hp
  · intro h
    have heq : r '' ({a.val}ᶜ : Set A) = ({a}ᶜ : Set C) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩ hh
        have hv : (r x : A) = a.val := congrArg Subtype.val (show r x = a from hh)
        by_cases hxc : x ∈ C
        · have hfv := congrArg Subtype.val (hfix ⟨x,hxc⟩)
          exact hx (hfv.symm.trans hv)
        · exact hap (hv.symm.trans (hout x hxc))
      · intro hz
        refine ⟨z.val, ?_, hfix z⟩
        intro hv
        exact hz (Subtype.ext hv)
    have him := h.image r hr.continuousOn
    rw [heq] at him
    exact ha him

end

section

variable {A : Type u} [TopologicalSpace A] [T1Space A]

theorem separated_side {p q : A} (hp : p ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)) (hqp : q ≠ p) :
    ∃ C D : Set A, IsClosed C ∧ IsClosed D ∧ p ∈ C ∧ C.Nontrivial ∧ q ∉ C ∧
      Cᶜ ⊆ D ∧ ∀ x ∈ C, x ∈ D → x = p := by
  classical
  change ¬ IsPreconnected ({p}ᶜ : Set A) at hp
  simp only [isPreconnected_iff_subset_of_disjoint_closed, not_forall,
    not_or] at hp
  obtain ⟨u, v, hu, hv, hcover, hinter, hnu, hnv⟩ := hp
  let C := insert p u
  let D := insert p v
  have inSides (x : A) : x ∈ C ∨ x ∈ D := by
    by_cases hx : x = p
    · exact Or.inl (Or.inl hx)
    · rcases hcover hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  have meet (x : A) (hx : x ∈ C) (hy : x ∈ D) : x = p := by
    by_contra hn
    have hm : x ∈ ({p}ᶜ : Set A) ∩ (u ∩ v) :=
      ⟨hn, (mem_insert_iff.mp hx).resolve_left hn, (mem_insert_iff.mp hy).resolve_left hn⟩
    rw [hinter] at hm
    exact hm
  have nonU : C.Nontrivial := by
    obtain ⟨x, hx, hxv⟩ := Set.not_subset.mp hnv
    exact ⟨x,Or.inr ((hcover hx).resolve_right hxv),p,Or.inl rfl,hx⟩
  have nonV : D.Nontrivial := by
    obtain ⟨x, hx, hxu⟩ := Set.not_subset.mp hnu
    exact ⟨x,Or.inr ((hcover hx).resolve_left hxu),p,Or.inl rfl,hx⟩
  by_cases hx : q ∈ C
  · exact ⟨D, C, isClosed_singleton.union hv, isClosed_singleton.union hu, Or.inl rfl, nonV,
      fun hd => hqp (meet q hx hd), fun x h => (inSides x).resolve_right h,
      fun x hd hc => meet x hc hd⟩
  · exact ⟨C, D, isClosed_singleton.union hu, isClosed_singleton.union hv, Or.inl rfl, nonU, hx,
      fun x h => (inSides x).resolve_left h, meet⟩

/-- A connected T1 space with a finite set of at least two cut points contains
a closed nondegenerate connected subset of strictly smaller cut-point count.
One can prescribe a cut point q to omit and a different cut point p to keep. -/
theorem finite_cut_points [ConnectedSpace A] (hf : (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).Finite)
    {p q : A} (hp : p ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)) (hq : q ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)) (hqp : q ≠ p) :
    ∃ C : Set A, IsClosed C ∧ IsConnected C ∧ C.Nontrivial ∧ p ∈ C ∧ q ∉ C ∧
      (({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C)).ncard < (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).ncard ∧ ¬ Nonempty (C ≃ₜ A) := by
  classical
  obtain ⟨C, D, hc, hd, hpC, hnt, hqC, hcover, hmeet⟩ := separated_side hp hqp
  obtain ⟨r, hr, hfix, hout⟩ := side_retract C D p hpC hc hd hcover hmeet
  have himg : Set.range (fun x => (r x : A)) = C := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (r y).property
    · intro hx
      exact ⟨x,congrArg Subtype.val (hfix ⟨x,hx⟩)⟩
  have hconn : IsConnected C := by
    rw [← himg]
    exact isConnected_range (continuous_subtype_val.comp hr)
  have hsub := side_cutPoints_subset hp r hr hfix hout
  have hstrict : Subtype.val '' ({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C) ⊂ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) := by
    refine ⟨hsub, ?_⟩
    intro hrev
    obtain ⟨z, _, hz⟩ := hrev hq
    exact hqC (hz ▸ z.property)
  have hcard := Set.ncard_lt_ncard hstrict hf
  rw [Subtype.val_injective.injOn.ncard_image] at hcard
  refine ⟨C, hc, hconn, hnt, hpC, hqC, hcard, ?_⟩
  rintro ⟨e⟩
  have heq : (({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C)).ncard = (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).ncard :=
    Set.ncard_congr' (e.toEquiv.subtypeEquiv fun x => (cutPoints_map_iff e x).symm)
  exact hcard.ne heq

end

section

variable {A : Type u} [TopologicalSpace A] [T1Space A] [ConnectedSpace A]

/-- Even a sole cut point can be lost when its puncture has an open connected
component. U is any nonempty connected clopen part of the puncture. -/
theorem cut_with_clopen_part (hf : (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).Finite)
    (p : A) (hp : p ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)) (U : Set ({p}ᶜ : Set A)) (hU : IsClopen U)
    (hconn : IsConnected U) :
    ∃ C : Set A, IsClosed C ∧ IsConnected C ∧ C.Nontrivial ∧ p ∈ C ∧
      (({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C)).ncard < (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).ncard ∧ ¬ Nonempty (C ≃ₜ A) := by
  classical
  let punct := ({p}ᶜ : Set A)
  let C : Set A := (Subtype.val '' (Uᶜ : Set punct))ᶜ
  let D : Set A := (Subtype.val '' U)ᶜ
  have hopen : IsOpen punct := isClosed_singleton.isOpen_compl
  have hc : IsClosed C := (hopen.isOpenMap_subtype_val _ hU.isClosed.isOpen_compl).isClosed_compl
  have hd : IsClosed D := (hopen.isOpenMap_subtype_val _ hU.isOpen).isClosed_compl
  have hin (x : punct) : x.val ∈ C ↔ x ∈ U := by
    change x.val ∉ Subtype.val '' Uᶜ ↔ x ∈ U
    simp [show (x.val : A) ≠ p from x.property]
  have houtD (x : punct) : x.val ∈ D ↔ x ∉ U := by
    change x.val ∉ Subtype.val '' U ↔ x ∉ U
    simp [show (x.val : A) ≠ p from x.property]
  have hpC : p ∈ C := by
    rintro ⟨z, _, hz⟩
    exact z.property hz
  have hCD : Cᶜ ⊆ D := by
    intro x hx
    by_cases h : x = p
    · exact False.elim (hx (h ▸ hpC))
    · let z : punct := ⟨x,h⟩
      exact (houtD z).2 (fun hz => hx ((hin z).2 hz))
  have hmeet (x : A) (hx : x ∈ C) (hx' : x ∈ D) : x = p := by
    by_contra h
    let z : punct := ⟨x,h⟩
    exact (houtD z).1 hx' ((hin z).1 hx)
  obtain ⟨r, hr, hfix, hrout⟩ := side_retract C D p hpC hc hd hCD hmeet
  have himg : Set.range (fun x => (r x : A)) = C := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (r y).property
    · intro hx
      exact ⟨x,congrArg Subtype.val (hfix ⟨x,hx⟩)⟩
  have hCc : IsConnected C := himg ▸ isConnected_range (continuous_subtype_val.comp hr)
  let cp : C := ⟨p,hpC⟩
  have hpunc : (Subtype.val : C → A) '' ({cp}ᶜ : Set C) = (Subtype.val : punct → A) '' U := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hne : z.val ≠ p := fun h => hz (Subtype.ext h)
      exact ⟨⟨z.val,hne⟩, (hin ⟨z.val,hne⟩).1 z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z.val, (hin z).2 hz⟩, ?_, rfl⟩
      intro h
      exact z.property (congrArg Subtype.val (show (⟨z.val, (hin z).2 hz⟩ : C) = cp from h))
  have hnc : cp ∉ ({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C) := by
    intro h
    apply h
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hpunc]
    exact hconn.isPreconnected.image _ continuous_subtype_val.continuousOn
  have hsub := side_cutPoints_subset hp r hr hfix hrout
  have strict : Subtype.val '' ({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C) ⊂ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) := by
    refine ⟨hsub, ?_⟩
    intro hrev
    obtain ⟨y, hy, he⟩ := hrev hp
    have hycp : y = cp := Subtype.ext he
    exact hnc (hycp ▸ hy)
  have hcard := Set.ncard_lt_ncard strict hf
  rw [Subtype.val_injective.injOn.ncard_image] at hcard
  obtain ⟨z,hz⟩ := hconn.nonempty
  refine ⟨C,hc,hCc,⟨z.val,(hin z).2 hz,p,hpC,z.property⟩,hpC,hcard,?_⟩
  rintro ⟨e⟩
  exact hcard.ne (Set.ncard_congr' (e.toEquiv.subtypeEquiv fun x => (cutPoints_map_iff e x).symm))

/-- A finite component space of a puncture is discrete, so each of its components is clopen. -/
theorem finite_branching_cut (hf : (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).Finite) (p : A) (hp : p ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A))
    [Finite (ConnectedComponents ({p}ᶜ : Set A))] :
    ∃ C : Set A, IsClosed C ∧ IsConnected C ∧ C.Nontrivial ∧ p ∈ C ∧
      (({a : C | ¬ IsPreconnected ({a}ᶜ : Set C)} : Set C)).ncard < (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).ncard ∧ ¬ Nonempty (C ≃ₜ A) := by
  classical
  have hn : ({p}ᶜ : Set A).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hp
    rw [h]
    exact isPreconnected_empty
  obtain ⟨z,hz⟩ := hn
  let x : ({p}ᶜ : Set A) := ⟨z, hz⟩
  apply cut_with_clopen_part hf p hp (connectedComponent x) _ isConnected_connectedComponent
  refine ⟨isClosed_connectedComponent, ?_⟩
  have hs : IsOpen ({(x : ConnectedComponents ({p}ᶜ : Set A))} :
      Set (ConnectedComponents ({p}ᶜ : Set A))) := isOpen_discrete _
  simpa only [connectedComponents_preimage_singleton] using
    hs.preimage ConnectedComponents.isQuotientMap_coe.continuous

end

section

variable {A : Type u} [TopologicalSpace A] [ConnectedSpace A]

/-- If no singleton disconnects A and a finite set S disconnects it, we can
take the witness to be A minus a proper subset of S. -/
theorem finite_separator [Infinite A] (h0 : ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) = ∅)
    (S : Set A) (hS : S.Finite) (hd : ¬ IsPreconnected Sᶜ) :
    ∃ T ⊂ S, IsConnected Tᶜ ∧ Tᶜ.Nontrivial ∧ ¬ Nonempty ((Tᶜ : Set A) ≃ₜ A) := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact False.elim (hd (by simp [isPreconnected_univ]))
  | @insert a S ha hS ih =>
    by_cases h : IsPreconnected Sᶜ
    · refine ⟨S, Set.ssubset_insert ha, ⟨hS.infinite_compl.nonempty, h⟩,
        hS.infinite_compl.nontrivial, ?_⟩
      rintro ⟨e⟩
      let x : (Sᶜ : Set A) := ⟨a, ha⟩
      have hx : x ∉ ({a : (Sᶜ : Set A) | ¬ IsPreconnected ({a}ᶜ : Set (Sᶜ : Set A))} : Set (Sᶜ : Set A)) := by
        intro hm
        have him := (cutPoints_map_iff e x).2 hm
        rw [h0] at him
        exact him
      have hpre : IsPreconnected ({x}ᶜ : Set (Sᶜ : Set A)) := Classical.not_not.mp hx
      have proj : (Subtype.val : (Sᶜ : Set A) → A) '' ({x}ᶜ : Set (Sᶜ : Set A)) = (insert a S)ᶜ := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩ hh
          rcases mem_insert_iff.mp hh with hz | hs
          · exact hw (Subtype.ext hz)
          · exact w.property hs
        · intro hz
          have hs : z ∉ S := fun hm => hz (Or.inr hm)
          refine ⟨⟨z,hs⟩, ?_, rfl⟩
          intro he
          exact hz (Or.inl (congrArg Subtype.val (show (⟨z,hs⟩ : (Sᶜ : Set A)) = x from he)))
      apply hd
      rw [← proj]
      exact hpre.image _ continuous_subtype_val.continuousOn
    · obtain ⟨T,hT,hc,hn,he⟩ := ih h
      exact ⟨T,hT.trans (Set.ssubset_insert ha),hc,hn,he⟩

/-- Necessary alternatives for a space homeomorphic to each of its nondegenerate
connected subsets, assuming it has finitely many cut points. -/
theorem finite_counterexample_shape [T1Space A] [Infinite A] (hf : (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).Finite)
    (hall : ∀ C : Set A, IsConnected C → C.Nontrivial → Nonempty (C ≃ₜ A)) :
    (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).Subsingleton ∧
    (∀ (p : A), p ∈ ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) →
      Infinite (ConnectedComponents ({p}ᶜ : Set A)) ∧
      ∀ x : ({p}ᶜ : Set A), ¬ IsOpen (connectedComponent x)) ∧
    (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) = ∅ → ∀ S : Set A, S.Finite → IsConnected Sᶜ ∧ Nonempty ((Sᶜ : Set A) ≃ₜ A)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq
    by_contra hpq
    obtain ⟨C,_,hc,hn,_,_,_,he⟩ := finite_cut_points hf hp hq (Ne.symm hpq)
    exact he (hall C hc hn)
  · intro p hp
    constructor
    · apply not_finite_iff_infinite.mp
      intro hfin
      let := hfin
      obtain ⟨C,_,hc,hn,_,_,he⟩ := finite_branching_cut hf p hp
      exact he (hall C hc hn)
    · intro x hxo
      obtain ⟨C,_,hc,hn,_,_,he⟩ := cut_with_clopen_part hf p hp
        (connectedComponent x) ⟨isClosed_connectedComponent,hxo⟩ isConnected_connectedComponent
      exact he (hall C hc hn)
  · intro h0 S hS
    have hpre : IsPreconnected Sᶜ := by
      by_contra hd
      obtain ⟨T,_,hc,hn,he⟩ := finite_separator h0 S hS hd
      exact he (hall Tᶜ hc hn)
    have hc : IsConnected Sᶜ := ⟨hS.infinite_compl.nonempty,hpre⟩
    exact ⟨hc,hall Sᶜ hc hS.infinite_compl.nontrivial⟩

end

section

variable {E : Type u} {A : Type u} {B : Type v}
variable [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]

theorem cut_image (e : A ≃ₜ B) : e '' ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) = ({a : B | ¬ IsPreconnected ({a}ᶜ : Set B)} : Set B) := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  constructor
  · rintro ⟨x,hx,he⟩
    rw [e.injective he] at hx
    exact (cutPoints_map_iff e a).2 hx
  · exact fun hy => ⟨a,(cutPoints_map_iff e a).1 hy,rfl⟩

theorem cut_finite_iff (e : A ≃ₜ B) : (({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A)).Finite ↔ (({a : B | ¬ IsPreconnected ({a}ᶜ : Set B)} : Set B)).Finite := by
  constructor
  · intro h
    rw [← cut_image e]
    exact h.image e
  · intro h
    rw [← cut_image e.symm]
    exact h.image e.symm

theorem cut_empty_iff (e : A ≃ₜ B) : ({a : A | ¬ IsPreconnected ({a}ᶜ : Set A)} : Set A) = ∅ ↔ ({a : B | ¬ IsPreconnected ({a}ᶜ : Set B)} : Set B) = ∅ := by
  rw [← cut_image e,Set.image_eq_empty]

theorem subset_homeomorphic {X Z : Set E} (hZX : Z ⊆ X)
    (hZc : IsConnected Z) (hZn : Z.Nontrivial)
    (hall : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    ∀ C : Set Z, IsConnected C → C.Nontrivial → Nonempty (C ≃ₜ Z) := by
  intro C hc hn
  obtain ⟨e⟩ := hall Z hZX hZc hZn
  have hsub : (Subtype.val : Z → E) '' C ⊆ X := by
    rintro _ ⟨z,_,rfl⟩
    exact hZX z.property
  obtain ⟨f⟩ := hall _ hsub (hc.image _ continuous_subtype_val.continuousOn)
    (hn.image Subtype.val_injective)
  exact ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage C).trans f).trans e.symm⟩

/-- Three possible topological profiles across all the connected subspaces of
a counterexample. In the first, finite point deletions preserve connectedness.
In the second, puncturing the unique cut point leaves infinitely many components
and no component is open. In the third there are infinitely many cut points. -/
theorem hereditary_cut_cases [T1Space E] (X : Set E)
    (hall : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X)) :
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ∀ S : Set Z, S.Finite → IsConnected Sᶜ) ∨
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ∃ p : Z, ({a : Z | ¬ IsPreconnected ({a}ᶜ : Set Z)} : Set Z) = {p} ∧ Infinite (ConnectedComponents ({p}ᶜ : Set Z)) ∧
        ∀ x : ({p}ᶜ : Set Z), ¬ IsOpen (connectedComponent x)) ∨
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → (({a : Z | ¬ IsPreconnected ({a}ᶜ : Set Z)} : Set Z)).Infinite) := by
  classical
  by_cases hf : (({a : X | ¬ IsPreconnected ({a}ᶜ : Set X)} : Set X)).Finite
  · by_cases h0 : ({a : X | ¬ IsPreconnected ({a}ᶜ : Set X)} : Set X) = ∅
    · left
      intro Z hZX hc hn S hS
      let : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hc
      let : Nontrivial Z := Set.nontrivial_coe_sort.mpr hn
      let : Infinite Z := PreconnectedSpace.infinite
      obtain ⟨e⟩ := hall Z hZX hc hn
      exact ((finite_counterexample_shape ((cut_finite_iff e).2 hf)
        (subset_homeomorphic hZX hc hn hall)).2.2 ((cut_empty_iff e).2 h0) S hS).1
    · right
      left
      intro Z hZX hc hn
      let : ConnectedSpace Z := isConnected_iff_connectedSpace.mp hc
      let : Nontrivial Z := Set.nontrivial_coe_sort.mpr hn
      let : Infinite Z := PreconnectedSpace.infinite
      obtain ⟨e⟩ := hall Z hZX hc hn
      obtain ⟨hsmall,hpun,_⟩ := finite_counterexample_shape ((cut_finite_iff e).2 hf)
        (subset_homeomorphic hZX hc hn hall)
      obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.2 (fun he => h0 ((cut_empty_iff e).1 he))
      refine ⟨p, ?_, hpun p hp⟩
      ext z
      constructor
      · intro hz
        exact hsmall hz hp
      · rintro rfl
        exact hp
  · right
    right
    intro Z hZX hc hn hZfin
    obtain ⟨e⟩ := hall Z hZX hc hn
    exact hf ((cut_finite_iff e).1 hZfin)

end

/-- Every nondegenerate connected subspace stays connected after every finite deletion. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ S : Set Z, S.Finite → IsConnected Sᶜ) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)


/-- Every nondegenerate connected subspace has one cut point. Its puncture has infinitely many connected components, none open. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∃ p : Z,
      ({a : Z | ¬ IsPreconnected ({a}ᶜ : Set Z)} : Set Z) = {p} ∧ Infinite (ConnectedComponents ({p}ᶜ : Set Z)) ∧
      ∀ x : ({p}ᶜ : Set Z), ¬ IsOpen (connectedComponent x)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)


/-- Every nondegenerate connected subspace has infinitely many cut points. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → (({a : Z | ¬ IsPreconnected ({a}ᶜ : Set Z)} : Set Z)).Infinite) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → H3 → OMA.R_Erdos910_erdos_910_parts_i_R3.H2 := by
  intro h1 h2 h3 n X hc hn hk
  by_contra failed
  have hall : ∀ Y ⊆ X, IsConnected Y → Y.Nontrivial → Nonempty (Y ≃ₜ X) := by
    intro Y hYX hYc hYn
    by_contra he
    exact failed ⟨Y,hYX,hYc,hYn,he⟩
  rcases hereditary_cut_cases X hall with h | h | h
  · exact failed (h1 n X hc hn hk h)
  · exact failed (h2 n X hc hn hk h)
  · exact failed (h3 n X hc hn hk h)

end OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R2
