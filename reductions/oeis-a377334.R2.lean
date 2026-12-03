import OMAStatements.S_oeis_a377334

/-!
# Symmetric polycubes in the ordered chamber

For even orders the remaining comparison enumerates finite subsets of triples
of sorted absolute coordinates. Each triple carries the cardinality of its
signed-permutation orbit. A positive diagonal radius d requires at least
24d − 4 cells, attained by the subdivided cube frame. If m positive diagonal
layers occur then 32m ≤ n + 12 and n ≡ n % 2 + 8m modulo six.

For the odd-order comparison, removing the center injects the removable
polycubes into even polycubes that meet the first coordinate shell. Each
exception is in bijection with a connected rooted arm of one sixth the
noncentral volume. Gluing its six signed copies recovers the original shape.

The chamber enumeration follows the method recorded in the problem notes on
30 November 2026. The tied-coordinate path argument adapts the merged first
reduction in reductions/oeis-a377334.R1.lean.
-/

namespace OMA.PolycubeShell

open OMA.S_oeis_a377334

private theorem cut_path {α : Type*} {R : α → α → Prop} {a b : α}
    (r : Relation.ReflTransGen R a b) (P : α → Prop) (ha : P a) (hb : ¬P b) :
    ∃ u v, R u v ∧ P u ∧ ¬P v := by
  classical
  induction r with
  | refl => exact (hb ha).elim
  | @tail c e _ step ih =>
    by_cases h : P c
    · exact ⟨c,e,step,h,hb⟩
    · exact ih h

/-- A path from a positive body-diagonal point to its negative first exits every inner octant in one coordinate. -/
theorem cross_level (S : Finset Cell) (hc : FaceConnected S) (hs : FullySymmetric S)
    (d k : ℕ) (hk : k<d) (hdiag : (fun _ : Fin 3 => (d:ℤ)) ∈ S) :
    ∃ p ∈ S, p 2 = (k:ℤ) ∧ ∀ j : Fin 3, j ≠ 2 → (k:ℤ) < p j := by
  classical
  have hneg : (fun _ : Fin 3 => -(d:ℤ)) ∈ S := by
    simpa using hs _ hdiag (Equiv.refl _) (fun _ => true)
  have hstart : ∀ i : Fin 3, (k:ℤ) < (fun _ : Fin 3 => (d:ℤ)) i := by intro i; change (k:ℤ) < (d:ℤ); exact_mod_cast hk
  have hend : ¬∀ i : Fin 3, (k:ℤ) < (fun _ : Fin 3 => -(d:ℤ)) i := by
    intro h; have hh := h 0; simp only at hh; omega
  obtain ⟨u,v,hedge,hu,hv⟩ := cut_path (hc.2 _ hdiag _ hneg) (fun p => ∀ i, (k:ℤ)<p i) hstart hend
  obtain ⟨hSu,hSv,j,hd,ho⟩ := hedge
  have hle : v j ≤ (k:ℤ) := by
    by_contra! h
    apply hv
    intro i
    by_cases he : i=j
    · simpa [he] using h
    · rw [← ho i he]; exact hu i
  have hj : v j = (k:ℤ) := by
    have ha : |u j-v j| ≤ 1 := hd.le
    have hh := (abs_le.mp ha).2
    have hh' := hu j
    omega
  let σ := Equiv.swap (2:Fin 3) j
  have hσ : σ 2 = j := Equiv.swap_apply_left ..
  refine ⟨fun i => v (σ i),?_,by simpa [hσ] using hj,?_⟩
  · simpa using hs v hSv σ (fun _ => false)
  · intro i hi
    have hne : σ i ≠ j := by rw [← hσ]; exact σ.injective.ne hi
    change (k:ℤ)< v (σ i)
    rw [← ho (σ i) hne]; exact hu _

theorem signed_abs (b : Bool) (z : ℤ) (h : 0 ≤ z) :
    |if b then -z else z| = z := by cases b <;> simp [abs_of_nonneg h]

theorem sign_injective {b c : Bool} {z : ℤ} (hz : 0 < z)
    (h : (if b then -z else z) = (if c then -z else z)) : b=c := by
  cases b <;> cases c <;> first | rfl | simp only [Bool.false_eq_true,if_false,if_true] at h; omega

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- The signed cells with a unique smallest absolute coordinate already account for all edge interiors of a cube of radius d. -/
theorem edge_interior_bound (S : Finset Cell) (hc : FaceConnected S) (hs : FullySymmetric S)
    (d : ℕ) (hd : 0<d) (hdiag : (fun _ : Fin 3 => (d:ℤ)) ∈ S) :
    12*(2*d-1) ≤ (S.filter fun p => ∃ i : Fin 3, ∀ j, j ≠ i → |p i| < |p j|).card := by
  classical
  choose p hp hlow hhigh using fun k : Fin d => cross_level S hc hs d k k.isLt hdiag
  let I := Finset.Ioo (-(d:ℤ)) (d:ℤ)
  let T := Fin 3 × ↥I × (Bool × Bool)
  let v (t : T) : ℤ := t.2.1.val
  let level (z : ↥I) : Fin d := ⟨z.val.natAbs, by
    have h:= Finset.mem_Ioo.mp z.property
    have ha : (z.val.natAbs:ℤ) < (d:ℤ) := by rw [Int.natCast_natAbs]; exact abs_lt.mpr h
    exact_mod_cast ha⟩
  let flags (t : T) : Fin 3 → Bool := ![t.2.2.1,t.2.2.2,decide (v t < 0)]
  let f (t : T) (j : Fin 3) : ℤ :=
    let k := Equiv.swap t.1 2 j
    if flags t k then -p (level t.2.1) k else p (level t.2.1) k
  have hf (t : T) : f t ∈ S :=
    hs _ (hp _) (Equiv.swap t.1 2) (fun j => flags t (Equiv.swap t.1 2 j))
  have small (t : T) : f t t.1 = v t := by
    have hz := hlow (level t.2.1)
    change p (level t.2.1) 2 = ((v t).natAbs:ℤ) at hz
    simp only [f,Equiv.swap_apply_left,hz,Int.natCast_natAbs]
    change (if decide (v t<0) then -|v t| else |v t|) = v t
    by_cases h : v t<0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  have large (t : T) (j : Fin 3) (hj : j ≠ t.1) : |v t| < |f t j| := by
    let σ := Equiv.swap t.1 (2:Fin 3)
    have hidx : σ j ≠ 2 := by
      have h : σ t.1 = 2 := Equiv.swap_apply_left ..
      rw [← h]; exact σ.injective.ne hj
    have h := hhigh (level t.2.1) (σ j) hidx
    change ((v t).natAbs:ℤ) < p (level t.2.1) (σ j) at h
    rw [Int.natCast_natAbs] at h
    change _ < |if flags t (σ j) then -p _ (σ j) else p _ (σ j)|
    rw [signed_abs _ _ ((abs_nonneg _).trans h.le)]; exact h
  have huniq (t : T) : ∃ i : Fin 3, ∀ j, j ≠ i → |f t i| < |f t j| :=
    ⟨t.1,fun j hj => (small t) ▸ large t j hj⟩
  have inj : Function.Injective f := by
    intro t s he
    have hi : t.1 = s.1 := by
      by_contra hn
      have ht := large t s.1 (Ne.symm hn)
      have hs' := large s t.1 hn
      rw [he,small] at ht
      rw [← he,small] at hs'
      omega
    have hv : t.2.1 = s.2.1 := by
      apply Subtype.ext
      change v t = v s
      rw [← small t,he,hi,small]
    obtain ⟨i,z,b,c⟩ := t
    obtain ⟨j,z',b',c'⟩ := s
    change i=j at hi
    change z=z' at hv
    subst j; subst z'
    have h0 := congrFun he (Equiv.swap i 2 0)
    have h1 := congrFun he (Equiv.swap i 2 1)
    simp only [f,Equiv.swap_apply_self] at h0 h1
    change (if b then -p (level z) 0 else p (level z) 0) =
      (if b' then -p (level z) 0 else p (level z) 0) at h0
    change (if c then -p (level z) 1 else p (level z) 1) =
      (if c' then -p (level z) 1 else p (level z) 1) at h1
    have hb := sign_injective ((Int.natCast_nonneg (level z).val).trans_lt (hhigh (level z) 0 (by decide))) h0
    have hc' := sign_injective ((Int.natCast_nonneg (level z).val).trans_lt (hhigh (level z) 1 (by decide))) h1
    subst b'; subst c'; rfl
  let F (t : T) : ↥(S.filter fun q => ∃ i : Fin 3, ∀ j, j ≠ i → |q i| < |q j|) :=
    ⟨f t,Finset.mem_filter.mpr ⟨hf t,huniq t⟩⟩
  have hcard := Fintype.card_le_of_injective F (fun _ _ h => inj (congrArg Subtype.val h))
  have hI : I.card = 2*d-1 := by dsimp [I]; rw [Int.card_Ioo]; omega
  simpa [T,Fintype.card_prod,hI,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hcard

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- Eight signed corners for each occupied positive diagonal radius. -/
theorem diagonal_bound (S : Finset Cell) (hs : FullySymmetric S) (D : Finset ℕ)
    (hp : ∀ k ∈ D, 0<k) (hD : ∀ k ∈ D, (fun _ : Fin 3 => (k:ℤ)) ∈ S) :
    8*D.card ≤ (S.filter fun p => ∀ i : Fin 3, |p i|=|p 0|).card := by
  classical
  let T := ↥D × (Fin 3 → Bool)
  let f (t : T) (i : Fin 3) : ℤ := if t.2 i then -(t.1.val:ℤ) else t.1.val
  have habs (t : T) (i : Fin 3) : |f t i|=(t.1.val:ℤ) := signed_abs _ _ (Int.natCast_nonneg _)
  have hS (t : T) : f t ∈ S := hs _ (hD _ t.1.property) (Equiv.refl _) t.2
  let F (t : T) : ↥(S.filter fun p => ∀ i : Fin 3, |p i|=|p 0|) :=
    ⟨f t,Finset.mem_filter.mpr ⟨hS t,fun i => (habs t i).trans (habs t 0).symm⟩⟩
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,e⟩ he
    have ha : (a.val:ℤ)=(c.val:ℤ) :=
      (habs (a,b) 0).symm.trans ((congrArg (fun z : ℤ => |z|) (congrFun he 0)).trans (habs (c,e) 0))
    have hz : a=c := Subtype.ext (by exact_mod_cast ha)
    subst c
    have hb : b=e := by
      funext i
      exact sign_injective (by exact_mod_cast hp a.val a.property) (congrFun he i)
    subst e; rfl
  have h := Fintype.card_le_of_injective F (fun _ _ he => hi (congrArg Subtype.val he))
  simpa [T,Fintype.card_prod,Fintype.card_fun,Nat.mul_comm] using h

theorem all_layers_bound (S : Finset Cell) (hc : FaceConnected S) (hs : FullySymmetric S)
    (d : ℕ) (hd : 0<d) (hdiag : (fun _ : Fin 3 => (d:ℤ)) ∈ S) (D : Finset ℕ)
    (hp : ∀ k ∈ D, 0<k) (hD : ∀ k ∈ D, (fun _ : Fin 3 => (k:ℤ)) ∈ S) :
    12*(2*d-1)+8*D.card ≤ S.card := by
  classical
  let E := S.filter fun p => ∃ i : Fin 3, ∀ j, j ≠ i → |p i| < |p j|
  let B := S.filter fun p => ∀ i : Fin 3, |p i|=|p 0|
  have hEB : Disjoint E B := Finset.disjoint_left.mpr fun p he hb => by
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp he).2
    have hh := (Finset.mem_filter.mp hb).2
    have hj : (i+1:Fin 3) ≠ i := by fin_cases i <;> decide
    have hl := hi (i+1) hj
    rw [hh i,hh (i+1)] at hl
    exact (lt_irrefl _ hl)
  have hsub : E∪B ⊆ S := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have htot : E.card+B.card ≤ S.card := by rw [← Finset.card_union_of_disjoint hEB]; exact Finset.card_le_card hsub
  exact (Nat.add_le_add (edge_interior_bound S hc hs d hd hdiag) (diagonal_bound S hs D hp hD)).trans htot

theorem diagonal_radius_bound (S : Finset Cell) (hc : FaceConnected S) (hs : FullySymmetric S)
    (d : ℕ) (hd : 0<d) (hdiag : (fun _ : Fin 3 => (d:ℤ)) ∈ S) : 24*d-4 ≤ S.card := by
  have h := all_layers_bound S hc hs d hd hdiag {d} (by simpa using hd) (by simpa using hdiag)
  simp only [Finset.card_singleton,mul_one] at h
  omega

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

theorem reach_symmetric {S : Finset Cell} {p q : Cell}
    (r : Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b) p q) :
    Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b) q p := by
  induction r with
  | refl => exact .refl
  | @tail a b r h ih =>
    obtain ⟨ha,hb,i,hv,he⟩ := h
    have step : b∈S ∧ a∈S ∧ FaceAdjacent b a :=
      ⟨hb,ha,i,by rwa [abs_sub_comm],fun j hj => (he j hj).symm⟩
    exact (Relation.ReflTransGen.single (r:=fun u v : Cell => u∈S ∧ v∈S ∧ FaceAdjacent u v) step).trans ih

theorem coordinate_segment (S : Finset Cell) (p : Cell) (i : Fin 3) (z t : ℤ) (hz : z≤t)
    (hall : ∀ k, z≤k → k≤t → Function.update p i k ∈ S) :
    Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b)
      (Function.update p i z) (Function.update p i t) := by
  classical
  have aux (n : ℕ) (hn : z+(n:ℤ)≤t) :
      Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b)
        (Function.update p i z) (Function.update p i (z+(n:ℤ))) := by
    induction n with
    | zero => simpa using (Relation.ReflTransGen.refl (r:=fun a b : Cell => a∈S ∧ b∈S ∧ FaceAdjacent a b)
        (a:=Function.update p i z))
    | succ n ih =>
      have hp : z+(n:ℤ) ≤ t := by omega
      apply (ih hp).tail
      refine ⟨hall _ (by omega) hp,hall _ (by omega) hn,i,?_,?_⟩
      · simp [Function.update_self]
      · intro j hj; simp [Function.update_of_ne hj]
  have he : z+((t-z).toNat:ℤ) = t := by omega
  simpa only [he] using aux (t-z).toNat (by omega)

/-- The cube graph, with each geometric edge subdivided at its integer points, realizes the volume lower bound. -/
theorem cube_frame (d : ℕ) (hd : 0 < d) :
    ∃ S : Finset Cell, FaceConnected S ∧ FullySymmetric S ∧
      (fun _ : Fin 3 => (d:ℤ)) ∈ S ∧ S.card = 24*d-4 := by
  classical
  let D : ℤ := d
  have hD : 0 < D := by change (0:ℤ)<(d:ℤ); exact_mod_cast hd
  let box := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-D) D)
  let S := box.filter (fun p => ∃ i : Fin 3, ∀ j, j ≠ i → |p j|=D)
  have mem (p : Cell) : p∈S ↔ (∀ i, |p i|≤D) ∧ ∃ i : Fin 3, ∀ j, j ≠ i → |p j|=D := by
    simp only [S,box,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]
  let top : Cell := fun _ => D
  have htop : top ∈ S := (mem _).mpr ⟨fun _ => by simp [top,abs_of_pos hD],0,fun _ _ => abs_of_pos hD⟩
  have hsym : FullySymmetric S := by
    intro p hp σ b
    obtain ⟨hbound,i,hi⟩ := (mem p).mp hp
    apply (mem _).mpr
    constructor
    · intro j; cases hb : b j <;> simpa [hb,abs_neg] using hbound (σ j)
    · refine ⟨σ.symm i,?_⟩
      intro j hj
      have hne : σ j ≠ i := fun he => hj (σ.injective (he.trans (σ.apply_symm_apply i).symm))
      cases hb : b j <;> simpa [hb,abs_neg] using hi _ hne
  let R (a b : Cell) := a∈S ∧ b∈S ∧ FaceAdjacent a b
  have tocorner (p : Cell) (i : Fin 3) (low : -D≤p i) (high : p i≤D)
      (outside : ∀ j, j≠i → |p j|=D) :
      Relation.ReflTransGen R p (Function.update p i D) := by
    have e : Function.update p i (p i)=p := Function.update_eq_self i p
    have hh := coordinate_segment S p i (p i) D high (by
      intro k hk hkt
      apply (mem _).mpr
      refine ⟨?_,i,?_⟩
      · intro j
        by_cases he : j=i
        · subst j; simp only [Function.update_self]; exact abs_le.mpr ⟨low.trans hk,hkt⟩
        · rw [Function.update_of_ne he,outside j he]
      · intro j hj; rw [Function.update_of_ne hj,outside j hj])
    simpa only [e] using hh
  have fromcorner (p : Cell) (hcorner : ∀ j, |p j|=D) : Relation.ReflTransGen R p top := by
    have step (q : Cell) (hq : ∀ j, |q j|=D) (i : Fin 3) :
        Relation.ReflTransGen R q (Function.update q i D) ∧
          ∀ j, |Function.update q i D j|=D := by
      refine ⟨tocorner q i ((abs_le.mp (hq i).le).1) ((abs_le.mp (hq i).le).2) (fun j _ => hq j),?_⟩
      intro j
      by_cases h : j=i
      · subst j; simp [abs_of_pos hD]
      · simp [Function.update_of_ne h,hq j]
    obtain ⟨r0,h0⟩ := step p hcorner 0
    obtain ⟨r1,h1⟩ := step _ h0 1
    obtain ⟨r2,_⟩ := step _ h1 2
    have he : Function.update (Function.update (Function.update p 0 D) 1 D) 2 D = top := by
      funext i; fin_cases i <;> simp [top,Function.update]
    rw [he] at r2; exact (r0.trans r1).trans r2
  have hconnect (p : Cell) (hp : p∈S) : Relation.ReflTransGen R p top := by
    obtain ⟨hbound,i,hi⟩ := (mem p).mp hp
    apply (tocorner p i ((abs_le.mp (hbound i)).1) ((abs_le.mp (hbound i)).2) hi).trans
    apply fromcorner
    intro j
    by_cases h : j=i
    · subst j; simp [abs_of_pos hD]
    · simp [Function.update_of_ne h,hi j h]
  have hc : FaceConnected S := ⟨⟨top,htop⟩,fun p hp q hq => (hconnect p hp).trans (reach_symmetric (hconnect q hq))⟩
  refine ⟨S,hc,hsym,htop,Nat.le_antisymm ?_ (diagonal_radius_bound S hc hsym d hd htop)⟩
  let corners := (Finset.univ : Finset (Fin 3 → Bool)).image (fun b i => if b i then -D else D)
  let I := Finset.Ioo (-D) D
  let T := Fin 3 × ↥I × (Bool × Bool)
  let edge (t : T) (j : Fin 3) : ℤ :=
    ![if t.2.2.1 then -D else D,if t.2.2.2 then -D else D,t.2.1.val] (Equiv.swap t.1 2 j)
  let edges := Finset.univ.image edge
  have sign (a : ℤ) (h : |a|=D) : (if decide (a<0) then -D else D) = a := by
    by_cases hh : a<0 <;> simp [hh] <;> (first | rw [abs_of_neg hh] at h | rw [abs_of_nonneg (le_of_not_gt hh)] at h) <;> omega
  have hsub : S ⊆ edges ∪ corners := by
    intro p hp
    obtain ⟨hbound,i,hi⟩ := (mem p).mp hp
    by_cases hface : |p i|=D
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨fun j => decide (p j<0),Finset.mem_univ _,?_⟩
      funext j
      apply sign
      by_cases h : j=i
      · simpa [h] using hface
      · exact hi j h
    · have hlt := lt_of_le_of_ne (hbound i) hface
      let z : ↥I := ⟨p i,Finset.mem_Ioo.mpr (abs_lt.mp hlt)⟩
      let σ := Equiv.swap i (2:Fin 3)
      have he (a : Fin 3) (ha : a≠2) : σ a ≠ i := by
        have hσ : σ 2=i := Equiv.swap_apply_right ..
        rw [← hσ]; exact σ.injective.ne ha
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨(i,z,decide (p (σ 0)<0),decide (p (σ 1)<0)),Finset.mem_univ _,?_⟩
      funext j
      have h := σ.surjective j
      obtain ⟨a, rfl⟩ := h
      change ![if decide (p (σ 0)<0) then -D else D,if decide (p (σ 1)<0) then -D else D,p i] (σ (σ a)) = p (σ a)
      rw [show σ (σ a) = a from Equiv.swap_apply_self ..]
      fin_cases a
      · exact sign _ (hi _ (he 0 (by decide)))
      · exact sign _ (hi _ (he 1 (by decide)))
      · change p i = p (σ 2); rw [show σ 2=i from Equiv.swap_apply_right ..]
  have hI : I.card = 2*d-1 := by dsimp [I,D]; rw [Int.card_Ioo]; omega
  have he : edges.card ≤ 12*(2*d-1) := by
    have hh := Finset.card_image_le (s:=Finset.univ) (f:=edge)
    simpa [edges,T,Fintype.card_prod,hI,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh
  have hv : corners.card ≤ 8 := by
    apply (Finset.card_image_le).trans
    decide
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le edges corners)
  omega

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- The minimum possible volume at a prescribed positive diagonal radius. -/
theorem minimum_volume_at_radius (d : ℕ) (hd : 0<d) :
    IsLeast {n : ℕ | ∃ S : Finset Cell, FaceConnected S ∧ FullySymmetric S ∧
      (fun _ : Fin 3 => (d:ℤ))∈S ∧ S.card=n} (24*d-4) := by
  refine ⟨cube_frame d hd,?_⟩
  rintro n ⟨S,hc,hs,hit,rfl⟩
  exact diagonal_radius_bound S hc hs d hd hit

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- Off the body diagonals, cyclic coordinate permutation has no fixed cells,
and central inversion has no fixed cells. Each remainder has size divisible by six. -/
theorem off_diagonal_six (S : Finset Cell) (hs : FullySymmetric S) :
    6 ∣ (S.filter fun p => ¬∀ i : Fin 3, |p i| = |p 0|).card := by
  classical
  let T := S.filter fun p => ¬∀ i : Fin 3, |p i| = |p 0|
  have hneg {p : Cell} (hp : p∈T) : -p∈T := by
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · change (fun i => -p i) ∈ S
      simpa using hs p hm (Equiv.refl _) (fun _ => true)
    · simpa using ho
  let j : Equiv.Perm (Fin 3) := Equiv.addRight 1
  have hrot {p : Cell} (hp : p∈T) : (fun i => p (j i))∈T := by
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · simpa using hs p hm j (fun _ => false)
    · intro h
      apply ho
      intro i
      have h1 := h (j.symm i)
      have h0 := h (j.symm 0)
      simpa only [j.apply_symm_apply] using h1.trans h0.symm
  let f : Function.End ↥T := fun p => ⟨-p.val,hneg p.property⟩
  let g : Function.End ↥T := fun p => ⟨fun i => p.val (j i),hrot p.property⟩
  have hf : f^2^1=1 := by
    funext p
    apply Subtype.ext
    change -(-p.val) = p.val
    exact neg_neg _
  have hg : g^3^1=1 := by
    funext p
    apply Subtype.ext
    funext i
    change p.val (j (j (j i))) = p.val i
    have hi : j (j (j i)) = i := by
      change i+1+1+1=i
      fin_cases i <;> decide
    rw [hi]
  have hf0 : IsEmpty f.fixedPoints := ⟨fun ⟨p,hp⟩ => by
    have h := congrArg Subtype.val hp
    change -p.val = p.val at h
    have hz (i : Fin 3) : p.val i = 0 := by
      have ht := congrFun h i; change -p.val i=p.val i at ht; omega
    exact (Finset.mem_filter.mp p.property).2 fun i => by rw [hz i,hz 0]⟩
  have hg0 : IsEmpty g.fixedPoints := ⟨fun ⟨p,hp⟩ => by
    have h := congrArg Subtype.val hp
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change p.val 1=p.val 0 at h0
    change p.val 2=p.val 1 at h1
    apply (Finset.mem_filter.mp p.property).2
    intro i
    fin_cases i <;> first | rfl | exact congrArg (fun z : ℤ => |z|) h0 | exact congrArg (fun z : ℤ => |z|) (h1.trans h0)⟩
  have h2 := Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=1) hf
  have h3 := Equiv.Perm.card_fixedPoints_modEq (p:=3) (n:=1) hg
  have ha : 2 ∣ T.card := Nat.modEq_zero_iff_dvd.mp (by simpa [Fintype.card_eq_zero] using h2)
  have hb : 3 ∣ T.card := Nat.modEq_zero_iff_dvd.mp (by simpa [Fintype.card_eq_zero] using h3)
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd ha hb

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- The only nonmultiples of six in the signed-permutation orbit decomposition
come from the optional origin and the eight corners of positive body-diagonal layers. -/
theorem volume_congruence (S : Finset Cell) (hs : FullySymmetric S) :
    S.card % 6 = ((if (0:Cell)∈S then 1 else 0) +
      8*(S.filter fun p => 0<p 0 ∧ ∀ i : Fin 3, p i=p 0).card)%6 := by
  classical
  let P := S.filter fun p => 0<p 0 ∧ ∀ i : Fin 3, p i=p 0
  let body (p : Cell) := ∀ i : Fin 3, |p i|=|p 0|
  let B := S.filter fun p => p≠0 ∧ body p
  let T := ↥P × (Fin 3 → Bool)
  let f (t : T) (i : Fin 3) : ℤ := if t.2 i then -t.1.val 0 else t.1.val 0
  have hP (p : ↥P) : 0<p.val 0 ∧ ∀ i, p.val i=p.val 0 := (Finset.mem_filter.mp p.property).2
  have ab (t : T) (i : Fin 3) : |f t i|=t.1.val 0 := signed_abs _ _ (hP t.1).1.le
  have mem (t : T) : f t ∈ B := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_,fun i => (ab t i).trans (ab t 0).symm⟩
    · have he : (fun j => if t.2 j then -t.1.val j else t.1.val j) = f t := by
        funext j; rw [(hP t.1).2 j]
      rw [← he]
      exact hs _ (Finset.mem_filter.mp t.1.property).1 (Equiv.refl _) t.2
    · intro h
      have ha := ab t 0
      rw [h] at ha
      have hp := (hP t.1).1
      change |(0:ℤ)| = _ at ha
      rw [abs_zero] at ha; omega
  let F (t : T) : ↥B := ⟨f t,mem t⟩
  have inj : Function.Injective f := by
    rintro ⟨p,b⟩ ⟨q,c⟩ he
    have he0 : p.val 0=q.val 0 := (ab (p,b) 0).symm.trans
      ((congrArg (fun z : ℤ => |z|) (congrFun he 0)).trans (ab (q,c) 0))
    have hpq : p=q := Subtype.ext (funext fun i => ((hP p).2 i).trans (he0.trans ((hP q).2 i).symm))
    subst q
    have hbc : b=c := funext fun i => sign_injective (hP p).1 (congrFun he i)
    subst c; rfl
  have sur : Function.Surjective F := by
    intro p
    obtain ⟨hm,hn,hb⟩ := Finset.mem_filter.mp p.property
    have hpos : 0 < |p.val 0| := by
      by_contra! hh
      have hz : |p.val 0|=0 := le_antisymm hh (abs_nonneg _)
      apply hn; funext i
      exact abs_eq_zero.mp ((hb i).trans hz)
    let b (i : Fin 3) := decide (p.val i<0)
    let q : Cell := fun _ => |p.val 0|
    have he : (fun i => if b i then -p.val i else p.val i) = q := by
      funext i
      change (if b i then -p.val i else p.val i) = |p.val 0|
      rw [← hb i]
      by_cases h : p.val i<0
      · simp [b,h,abs_of_neg h]
      · simp [b,h,abs_of_nonneg (le_of_not_gt h)]
    have hq : q∈P := by
      refine Finset.mem_filter.mpr ⟨?_,hpos,fun _ => rfl⟩
      rw [← he]; exact hs p.val hm (Equiv.refl _) b
    refine ⟨(⟨q,hq⟩,b),Subtype.ext (funext fun i => ?_)⟩
    change (if b i then -|p.val 0| else |p.val 0|) = p.val i
    rw [← hb i]
    by_cases h : p.val i<0
    · simp [b,h,abs_of_neg h]
    · simp [b,h,abs_of_nonneg (le_of_not_gt h)]
  have hcount := Fintype.card_congr (Equiv.ofBijective F ⟨fun _ _ h => inj (congrArg Subtype.val h),sur⟩)
  have hB : B.card=8*P.card := by simpa [T,Fintype.card_prod,Fintype.card_fun,Nat.mul_comm] using hcount.symm
  have he : S.filter body = if (0:Cell)∈S then insert 0 B else B := by
    ext p
    by_cases h0 : (0:Cell)∈S <;> by_cases hp : p=0 <;> simp [h0,hp,B,body] at *
  have hzero : (0:Cell) ∉ B := by simp [B]
  have hsplit := Finset.card_filter_add_card_filter_not (s:=S) body
  have hrest := off_diagonal_six S hs
  change 6 ∣ (S.filter fun p => ¬body p).card at hrest
  obtain ⟨a,ha⟩ := hrest
  change S.card%6=((if (0:Cell)∈S then 1 else 0)+8*P.card)%6
  rw [he,ha] at hsplit
  by_cases h0 : (0:Cell)∈S
  · simp [h0,hzero,hB] at hsplit ⊢
    omega
  · simp [h0,hB] at hsplit ⊢
    omega

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- A connected anchored family of fixed order is contained in an explicit integer box. -/
theorem anchor_box (S : Finset Cell) (hc : FaceConnected S) (a : Cell) (ha : a∈S)
    (p : Cell) (hp : p∈S) (i : Fin 3) : |p i-a i|+1 ≤ (S.card:ℤ) := by
  have span {u v : Cell} (hu : u∈S) (hv : v∈S) (h : u i ≤ v i) : v i-u i+1 ≤ (S.card:ℤ) := by
    have sub : Finset.Icc (u i) (v i) ⊆ S.image (fun w => w i) := by
      intro n hn
      obtain ⟨huN,hNv⟩ := Finset.mem_Icc.mp hn
      by_cases hn0 : u i=n
      · exact Finset.mem_image.mpr ⟨u,hu,hn0⟩
      have start : u i < n := lt_of_le_of_ne huN hn0
      have stop : ¬v i < n := not_lt.mpr hNv
      let P := fun w : Cell => w i < n
      have cut {q w : Cell} (r : Relation.ReflTransGen (fun l h => l∈S ∧ h∈S ∧ FaceAdjacent l h) q w)
          (h0 : P q) (h1 : ¬P w) : ∃ t ∈ S, t i=n := by
        induction r with
        | refl => exact (h1 h0).elim
        | @tail t w r h ih =>
          by_cases hh : P t
          · obtain ⟨ht,hw,j,hj,ho⟩ := h
            refine ⟨w,hw,?_⟩
            change t i < n at hh
            change ¬w i < n at h1
            by_cases hij : i=j
            · subst j; have hl := (abs_le.mp hj.le).1; omega
            · have hl := ho i hij; omega
          · exact ih hh
      exact Finset.mem_image.mpr (cut (hc.2 u hu v hv) start stop)
    have hh := (Finset.card_le_card sub).trans (Finset.card_image_le (s:=S) (f:=fun w => w i))
    rw [Int.card_Icc] at hh; omega
  rcases le_total (a i) (p i) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact span ha hp h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; have hh := span hp ha h; omega

theorem centered_box (S : Finset Cell) (hc : FaceConnected S) (hs : FullySymmetric S)
    (p : Cell) (hp : p∈S) (i : Fin 3) : 2*|p i|+1 ≤ (S.card:ℤ) := by
  have hn : (fun j => -p j)∈S := by simpa using hs p hp (Equiv.refl _) (fun _ => true)
  have hh := anchor_box S hc _ hn p hp i
  change |p i- -p i|+1≤_ at hh
  rw [show p i- -p i = 2*p i by ring,abs_mul] at hh
  simpa using hh

theorem finite_anchored (a : Cell) (k : ℕ) :
    {A : Finset Cell | A.card=k ∧ a∈A ∧ FaceConnected A}.Finite := by
  classical
  let box := Fintype.piFinset (fun i => Finset.Icc (a i-(k:ℤ)) (a i+(k:ℤ)))
  apply box.powerset.finite_toSet.subset
  rintro A ⟨hN,ha,hc⟩
  apply Finset.mem_powerset.mpr
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := anchor_box A hc a ha p hp i
  rw [hN] at hh
  have h := abs_le.mp (show |p i-a i| ≤ (k:ℤ) by omega)
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334
open scoped Classical

theorem positive_diagonal_mem (S : Finset Cell) (hs : FullySymmetric S)
    (p : Cell) (hp : p∈S) (hdiag : ∀ i : Fin 3, |p i|=|p 0|) :
    (fun _ : Fin 3 => ((p 0).natAbs:ℤ)) ∈ S := by
  classical
  let b (i : Fin 3) := decide (p i<0)
  have he : (fun j => if b j then -p j else p j) = (fun _ : Fin 3 => ((p 0).natAbs:ℤ)) := by
    funext j
    rw [Int.natCast_natAbs,← hdiag j]
    by_cases h : p j<0
    · simp [b,h,abs_of_neg h]
    · simp [b,h,abs_of_nonneg (le_of_not_gt h)]
  rw [← he]; exact hs p hp (Equiv.refl _) b

theorem number_of_layers (S : Finset Cell) (hc : FaceConnected S) (hs : FullySymmetric S) :
    32*(S.filter fun p => 0<p 0 ∧ ∀ i : Fin 3, p i=p 0).card ≤ S.card+12 := by
  classical
  let P := S.filter fun p => 0<p 0 ∧ ∀ i : Fin 3, p i=p 0
  let D := P.image fun p => (p 0).natAbs
  have pos (p : Cell) (hp : p∈P) : 0<p 0 ∧ ∀ i, p i=p 0 := (Finset.mem_filter.mp hp).2
  have inj : Set.InjOn (fun p : Cell => (p 0).natAbs) ↑P := by
    intro p hp q hq h
    have h1 : p 0=q 0 := by
      have h' := congrArg (fun a : ℕ => (a:ℤ)) h
      simpa [Int.natCast_natAbs,abs_of_pos (pos p hp).1,abs_of_pos (pos q hq).1] using h'
    exact funext fun i => ((pos p hp).2 i).trans (h1.trans ((pos q hq).2 i).symm)
  have hcard : D.card=P.card := Finset.card_image_of_injOn inj
  by_cases hne : D.Nonempty
  · let d := D.max' hne
    have hpos (k : ℕ) (hk : k∈D) : 0<k := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
      exact Int.natAbs_pos.mpr (pos p hp).1.ne'
    have hhit (k : ℕ) (hk : k∈D) : (fun _ : Fin 3 => (k:ℤ)) ∈ S := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
      have he : p = fun _ : Fin 3 => ((p 0).natAbs:ℤ) := by
        funext i
        simpa [Int.natCast_natAbs,abs_of_pos (pos p hp).1] using (pos p hp).2 i
      exact he ▸ (Finset.mem_filter.mp hp).1
    have hd : d∈D := Finset.max'_mem D hne
    have hlow := all_layers_bound S hc hs d (hpos d hd) (hhit d hd) D hpos hhit
    have hsub : D ⊆ Finset.Icc 1 d := fun k hk => Finset.mem_Icc.mpr ⟨hpos k hk,Finset.le_max' _ _ hk⟩
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hh
    change 32*P.card ≤ S.card+12
    omega
  · have he : D=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,Finset.card_empty] at hcard
    change 32*P.card ≤ S.card+12; omega

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

/-- For a center whose removal separates the six signed axes, its positive first-coordinate
arm determines the full set and accounts for one sixth of all noncentral cells. -/
theorem arm_encoding (S : Finset Cell) (hs : FullySymmetric S) (hz : (0:Cell) ∈ S)
    (hdom : ∀ p ∈ S, p ≠ 0 → ∃ i : Fin 3, ∀ j, j≠i → |p j| < |p i|) :
    let A := S.filter fun p => ∀ j : Fin 3, j ≠ 0 → |p j| < p 0
    S.card = 6*A.card+1 ∧
    ∀ q : Cell, q∈S ↔ q=0 ∨ ∃ (i : Fin 3) (b : Bool) (p : Cell), p∈A ∧
      q=fun j => if b then -p (Equiv.swap i 0 j) else p (Equiv.swap i 0 j) := by
  classical
  let A := S.filter fun p => ∀ j : Fin 3, j ≠ 0 → |p j| < p 0
  let G (i : Fin 3) (b : Bool) (p : Cell) (j : Fin 3) :=
    if b then -p (Equiv.swap i 0 j) else p (Equiv.swap i 0 j)
  have hh (i b p) (hp : p∈S) : G i b p ∈ S := hs p hp (Equiv.swap i 0) (fun _ => b)
  have inv (i b p) : G i b (G i b p) = p := by
    funext j; cases b <;> simp [G,Equiv.swap_apply_self]
  have habs (i b p j) : |G i b p j| = |p (Equiv.swap i 0 j)| := by cases b <;> simp [G]
  have pos (p : Cell) (hp : p∈A) : 0<p 0 := (abs_nonneg (p 1)).trans_lt
    ((Finset.mem_filter.mp hp).2 1 (by decide))
  have axis (i b p) : G i b p i = if b then -p 0 else p 0 := by simp [G]
  have largest (i b p) (hp : p∈A) (j : Fin 3) (hj : j≠i) :
      |G i b p j| < |G i b p i| := by
    rw [habs,habs,Equiv.swap_apply_left, abs_of_pos (pos p hp)]
    apply (Finset.mem_filter.mp hp).2
    intro he
    apply hj
    apply (Equiv.swap i (0:Fin 3)).injective
    rwa [Equiv.swap_apply_left]
  have onto (q : Cell) (hq : q∈S) (hn : q≠0) : ∃ (i : Fin 3) (b : Bool) (p : Cell), p∈A ∧ q=G i b p := by
    obtain ⟨i,hi⟩ := hdom q hq hn
    let b := decide (q i<0)
    let p := G i b q
    have h0 : p 0=|q i| := by
      dsimp [p,G]; rw [Equiv.swap_apply_right]
      by_cases h : q i<0
      · simp [b,h,abs_of_neg h]
      · simp [b,h,abs_of_nonneg (le_of_not_gt h)]
    refine ⟨i,b,p,Finset.mem_filter.mpr ⟨hh _ _ _ hq,?_⟩,(inv _ _ _).symm⟩
    intro j hj
    rw [h0]
    change |G i b q j| < _
    rw [habs]
    apply hi
    intro he
    apply hj
    apply (Equiv.swap i (0:Fin 3)).injective
    rwa [Equiv.swap_apply_right]
  have decode (q : Cell) : q∈S ↔ q=0 ∨ ∃ (i : Fin 3) (b : Bool) (p : Cell), p∈A ∧ q=G i b p := by
    constructor
    · intro hq; by_cases hn : q=0
      · exact Or.inl hn
      · exact Or.inr (onto q hq hn)
    · rintro (rfl|⟨i,b,p,hp,rfl⟩)
      · exact hz
      · exact hh _ _ _ (Finset.mem_filter.mp hp).1
  let T := Fin 3 × Bool × ↥A
  let f (t : T) := G t.1 t.2.1 t.2.2.val
  have fnz (t : T) : f t ≠ 0 := by
    intro he
    have h := congrFun he t.1
    change G t.1 t.2.1 t.2.2.val t.1=0 at h
    rw [axis] at h
    have hp := pos t.2.2.val t.2.2.property
    split at h <;> omega
  have inj : Function.Injective f := by
    intro t s he
    have hi : t.1=s.1 := by
      by_contra h
      have h1 := largest t.1 t.2.1 t.2.2.val t.2.2.property s.1 (Ne.symm h)
      have h2 := largest s.1 s.2.1 s.2.2.val s.2.2.property t.1 h
      change |f t s.1| < |f t t.1| at h1
      change |f s t.1| < |f s s.1| at h2
      rw [he] at h1; omega
    obtain ⟨i,b,p⟩ := t
    obtain ⟨j,c,q⟩ := s
    change i=j at hi; subst j
    change G i b p.val=G i c q.val at he
    have hval := congrFun he i
    rw [axis,axis] at hval
    have hp := pos p.val p.property
    have hq := pos q.val q.property
    have hbc : b=c := by cases b <;> cases c <;> first | rfl | simp only [Bool.false_eq_true,if_false,if_true] at hval; omega
    subst c
    have h := congrArg (G i b) he
    rw [inv,inv] at h
    have hsub : p=q := Subtype.ext h
    subst q; rfl
  let F (t : T) : ↥(S.erase 0) := ⟨f t,Finset.mem_erase.mpr ⟨fnz t,hh _ _ _ (Finset.mem_filter.mp t.2.2.property).1⟩⟩
  have sur : Function.Surjective F := by
    intro q
    obtain ⟨h0,hq⟩ := Finset.mem_erase.mp q.property
    obtain ⟨i,b,p,hp,he⟩ := onto q.val hq h0
    exact ⟨(i,b,⟨p,hp⟩),Subtype.ext he.symm⟩
  have he := Fintype.card_congr (Equiv.ofBijective F ⟨fun _ _ h => inj (congrArg Subtype.val h),sur⟩)
  have hn : 6*A.card = (S.erase 0).card := by simpa [T,Fintype.card_prod,← Nat.mul_assoc] using he
  exact ⟨by change S.card=6*A.card+1; rw [hn,Finset.card_erase_add_one hz],decode⟩

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

private theorem symmetric_adj {p q : Cell} (ha : FaceAdjacent p q) : FaceAdjacent q p := by
  obtain ⟨i,hi,hh⟩ := ha
  exact ⟨i,by rwa [abs_sub_comm],fun j hj => (hh j hj).symm⟩

/-- A unit lattice edge cannot switch between two different strict dominant coordinates. -/
theorem edge_keeps_arm {p q : Cell} (ha : FaceAdjacent p q)
    (hp : ∀ j : Fin 3, j≠0 → |p j| < p 0)
    (hq : ∃ i : Fin 3, ∀ j, j≠i → |q j| < |q i|) :
    ∀ j : Fin 3, j≠0 → |q j| < q 0 := by
  obtain ⟨k,hk,he⟩ := ha
  obtain ⟨i,hi⟩ := hq
  have hp0 : 0<p 0 := (abs_nonneg (p 1)).trans_lt (hp 1 (by decide))
  have hdiff (j : Fin 3) : |p j-q j|≤1 := by
    by_cases h : j=k
    · simpa [h] using hk.le
    · rw [he j h,sub_self,abs_zero]; decide
  have hq0 : 0≤q 0 := by have hh := (abs_le.mp (hdiff 0)).2; omega
  have hi0 : i=0 := by
    by_contra h
    have h1 := hp i h
    have h2 := hi 0 (Ne.symm h)
    rw [abs_of_nonneg hq0] at h2
    by_cases h0 : k=0
    · subst k
      rw [he i h] at h1
      have hh := (abs_le.mp (hdiff 0)).2
      omega
    · have hpos := he 0 (Ne.symm h0)
      have hh := (abs_abs_sub_abs_le_abs_sub (q i) (p i)).trans (by rw [abs_sub_comm]; exact hdiff i : |q i-p i|≤1)
      have hh' := (abs_le.mp hh).2
      omega
  subst i; simpa [abs_of_nonneg hq0] using hi

theorem arm_geometry (S : Finset Cell) (hs : FullySymmetric S) (hc : FaceConnected S)
    (hz : (0:Cell)∈S) (hN : 1<S.card)
    (hdom : ∀ q∈S, q≠0 → ∃i : Fin 3, ∀j, j≠i → |q j| < |q i|) :
    let A := S.filter fun p => ∀ j : Fin 3, j≠0 → |p j| < p 0
    let e : Cell := ![1,0,0]
    e∈A ∧ FaceConnected A ∧ ∀ p∈A, ∀ σ : Equiv.Perm (Fin 3), σ 0=0 →
      ∀ b : Fin 3 → Bool, b 0=false → (fun j => if b j then -p (σ j) else p (σ j)) ∈ A := by
  classical
  let A := S.filter fun p => ∀ j : Fin 3, j≠0 → |p j| < p 0
  let e : Cell := ![1,0,0]
  have hSn (q : Cell) (hq : q∈S) (h : FaceAdjacent 0 q) : e∈S := by
    obtain ⟨i,hi,hr⟩ := h
    have hh : |q i|=1 := by simpa using hi
    let σ := Equiv.swap (0:Fin 3) i
    let b := decide (q i<0)
    have he : (fun j => if b then -q (σ j) else q (σ j)) = e := by
      funext j
      by_cases h0 : j=0
      · subst j
        change (if b then -q (σ 0) else q (σ 0))=1
        rw [show σ 0=i from Equiv.swap_apply_left ..]
        by_cases hq0 : q i<0
        · simpa [b,hq0,abs_of_neg hq0] using hh
        · simpa [b,hq0,abs_of_nonneg (le_of_not_gt hq0)] using hh
      · have hne : σ j≠i := by rw [← show σ 0=i from Equiv.swap_apply_left ..]; exact σ.injective.ne h0
        have hqz : q (σ j)=0 := (hr _ hne).symm
        have hez : e j=0 := by fin_cases j <;> simp_all [e]
        simp [hqz,hez]
    rw [← he]
    exact hs q hq σ (fun _ => b)
  obtain ⟨q,hq,hn⟩ := Finset.exists_mem_ne hN (0:Cell)
  have hstart : ∃ q∈S, FaceAdjacent 0 q := by
    have rr := hc.2 _ hz _ hq
    have go {u : Cell} (r : Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b) 0 u)
        (hu : u≠0) : ∃ w∈S, FaceAdjacent 0 w := by
      induction r with
      | refl => exact (hu rfl).elim
      | @tail t v r st ih =>
        by_cases ht : t=0
        · subst t; exact ⟨v,st.2.1,st.2.2⟩
        · exact ih ht
    exact go rr hn
  obtain ⟨w,hw,hed⟩ := hstart
  have heA : e∈A := by
    refine Finset.mem_filter.mpr ⟨hSn w hw hed,?_⟩
    intro j hj
    fin_cases j <;> simp_all [e]
  have root_only {p : Cell} (hp : p∈A) (ha : FaceAdjacent p 0) : p=e := by
    obtain ⟨i,hi,hh⟩ := ha
    have hpos := (abs_nonneg (p 1)).trans_lt ((Finset.mem_filter.mp hp).2 1 (by decide))
    have hi0 : i=0 := by
      by_contra h
      have hx := hh 0 (Ne.symm h)
      change p 0=0 at hx; omega
    subst i
    have hval : p 0=1 := by simpa [abs_of_pos hpos] using hi
    funext j
    fin_cases j
    · exact hval
    · exact hh 1 (by decide)
    · exact hh 2 (by decide)
  have boundary {p q : Cell} (hp : p∈A) (hq : q∈S) (hqa : q∉A) (ha : FaceAdjacent p q) : p=e := by
    by_cases h : q=0
    · subst q; exact root_only hp ha
    · exact (hqa (Finset.mem_filter.mpr ⟨hq,edge_keeps_arm ha (Finset.mem_filter.mp hp).2 (hdom q hq h)⟩)).elim
  let ret (p : Cell) := if p∈A then p else e
  let R (p q : Cell) := p∈A ∧ q∈A ∧ FaceAdjacent p q
  have estep {p q : Cell} (hp : p∈S) (hq : q∈S) (ha : FaceAdjacent p q) :
      Relation.ReflTransGen R (ret p) (ret q) := by
    by_cases h1 : p∈A <;> by_cases h2 : q∈A
    · simpa [ret,h1,h2] using (Relation.ReflTransGen.single (r:=R) (show R p q from ⟨h1,h2,ha⟩))
    · simpa [ret,h1,h2,boundary h1 hq h2 ha] using (Relation.ReflTransGen.refl (r:=R) (a:=e))
    · simpa [ret,h1,h2,boundary h2 hp h1 (symmetric_adj ha)] using (Relation.ReflTransGen.refl (r:=R) (a:=e))
    · simp [ret,h1,h2,Relation.ReflTransGen.refl]
  have hreach {p q : Cell}
      (r : Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b) p q) :
      Relation.ReflTransGen R (ret p) (ret q) := by
    induction r with
    | refl => exact .refl
    | tail r step ih => exact ih.trans (estep step.1 step.2.1 step.2.2)
  refine ⟨heA,⟨⟨e,heA⟩,?_⟩,?_⟩
  · intro p hp q hq
    have rr := hreach (hc.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
    change p∈A at hp
    change q∈A at hq
    change Relation.ReflTransGen R p q
    simpa only [ret,if_pos hp,if_pos hq] using rr
  · intro p hp σ hσ b hb
    obtain ⟨hS,hh⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hs p hS σ b,?_⟩
    intro j hj
    have hne : σ j≠0 := by rw [← hσ]; exact σ.injective.ne hj
    have h := hh (σ j) hne
    simp only [hb,hσ,Bool.false_eq_true,if_false]
    cases he : b j <;> simpa [he,abs_neg] using h

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334
open scoped Classical

/-- Sorting the absolute coordinates gives one representative for every orbit
of signed permutations. Both the representative map and its inverse on an
orbit are witnessed by explicit signed permutations. -/
theorem chamber_representatives :
    let Q (p : Cell) := (fun i => |p i|) ∘ Tuple.sort (fun i => |p i|)
    (∀ (p : Cell) (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool),
       Q (fun i => if b i then -p (σ i) else p (σ i)) = Q p) ∧
    (∀ p, ∃ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool),
       Q p = fun i => if b i then -p (σ i) else p (σ i)) ∧
    (∀ p, ∃ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool),
       p = fun i => if b i then -(Q p (σ i)) else Q p (σ i)) := by
  classical
  let Q (p : Cell) := (fun i => |p i|) ∘ Tuple.sort (fun i => |p i|)
  refine ⟨?_,?_,?_⟩
  · intro p σ b
    let a (i : Fin 3) := |p i|
    have he : (fun i => |if b i then -p (σ i) else p (σ i)|) = a ∘ σ := by
      funext i
      cases b i <;> simp [a]
    change (fun i => |if b i then -p (σ i) else p (σ i)|) ∘
      Tuple.sort (fun i => |if b i then -p (σ i) else p (σ i)|) = a ∘ Tuple.sort a
    rw [he,Tuple.comp_perm_comp_sort_eq_comp_sort]
  · intro p
    let σ := Tuple.sort (fun i => |p i|)
    refine ⟨σ, fun i => decide (p (σ i)<0), ?_⟩
    funext i
    change |p (σ i)| = _
    by_cases h : p (σ i)<0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  · intro p
    let σ := Tuple.sort (fun i => |p i|)
    refine ⟨σ.symm, fun i => decide (p i<0), ?_⟩
    funext i
    change p i = if decide (p i<0) then -|p (σ (σ.symm i))| else |p (σ (σ.symm i))|
    rw [σ.apply_symm_apply]
    by_cases h : p i<0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334
open scoped Classical

/-- Enumerate one set of sorted, nonnegative representatives per polycube.
The weight of a representative is the size of its signed-permutation orbit
and connectivity is tested on the geometric union of those orbits. -/
theorem count_chamber (n : ℕ) :
    polycubeCount n =
    let h := ((n-1)/2 : ℕ)
    let G := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(h:ℤ)) (h:ℤ))
    let Q (p : Cell) := (fun i => |p i|) ∘ Tuple.sort (fun i => |p i|)
    let K := (G.image Q).filter (fun p => (∀ i : Fin 3, p i=p 0) → (p 0).natAbs≤(n+4)/24)
    let weight (q : Cell) := ((Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool))).image
      (fun t => (fun i => if t.2 i then -q (t.1 i) else q (t.1 i) : Cell))).card
    (K.powerset.filter fun A =>
      let m := (A.filter fun p => 0<p 0 ∧ ∀ i : Fin 3, p i=p 0).card
      (∑ q ∈ A, weight q)=n ∧
      FaceConnected (G.filter fun p => Q p∈A) ∧ 32*m≤n+12 ∧ n%6=(n%2+8*m)%6).card := by
  classical
  let h := (n-1)/2
  let G := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(h:ℤ)) (h:ℤ))
  let Q (p : Cell) := (fun i => |p i|) ∘ Tuple.sort (fun i => |p i|)
  let P (p : Cell) := 0<p 0 ∧ ∀ i : Fin 3, p i=p 0
  let K := (G.image Q).filter (fun p => (∀ i : Fin 3, p i=p 0) → (p 0).natAbs≤(n+4)/24)
  let L (A : Finset Cell) := G.filter fun p => Q p∈A
  let weight (q : Cell) := ((Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool))).image
      (fun t => (fun i => if t.2 i then -q (t.1 i) else q (t.1 i) : Cell))).card
  let C := K.powerset.filter fun A =>
    (∑ q ∈ A, weight q)=n ∧ FaceConnected (L A) ∧
    32*(A.filter P).card≤n+12 ∧ n%6=(n%2+8*(A.filter P).card)%6
  have Gsym : FullySymmetric G := by
    intro p hp σ b
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp (σ i))
    apply Finset.mem_Icc.mpr
    cases hb : b i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
  have orb (S : Finset Cell) (hs : FullySymmetric S) (p : Cell) : Q p∈S ↔ p∈S := by
    constructor
    · intro hp
      obtain ⟨σ,b,eq⟩ := chamber_representatives.2.2 p
      exact eq.symm ▸ hs _ hp σ b
    · intro hp
      obtain ⟨σ,b,eq⟩ := chamber_representatives.2.1 p
      change Q p = _ at eq
      rw [eq]
      exact hs _ hp σ b
  have orbit_weight (q : Cell) (hq : q∈G.image Q) :
      weight q=(G.filter fun p => Q p=q).card := by
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hq
    have qg : q∈G := eq ▸ (orb G Gsym u).mpr hu
    have qq : Q q=q := by
      obtain ⟨σ,b,he⟩ := chamber_representatives.2.1 u
      change Q u=_ at he
      calc Q q = Q (fun i => if b i then -u (σ i) else u (σ i)) := congrArg Q (eq.symm.trans he)
           _ = Q u := chamber_representatives.1 u σ b
           _ = q := eq
    apply congrArg Finset.card
    ext p
    constructor
    · intro hp
      obtain ⟨⟨σ,b⟩,_,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Gsym q qg σ b,(chamber_representatives.1 q σ b).trans qq⟩
    · intro hp
      obtain ⟨_,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨σ,b,hp⟩ := chamber_representatives.2.2 p
      change p=(fun i => if b i then -(Q p (σ i)) else Q p (σ i)) at hp
      rw [he] at hp
      exact Finset.mem_image.mpr ⟨(σ,b),Finset.mem_univ _,hp.symm⟩
  have total (A : Finset Cell) (hA : A⊆G.image Q) : (∑ q ∈ A, weight q)=(L A).card := by
    exact (Finset.sum_congr rfl (fun q hq => orbit_weight q (hA hq))).trans
      (Finset.sum_card_fiberwise_eq_card_filter G A Q)
  have fixed (p : Cell) (hp : P p) : Q p=p := by
    funext i
    change |p (Tuple.sort (fun j => |p j|) i)| = p i
    rw [hp.2 _,hp.2 i,abs_of_pos hp.1]
  have recov (S : Finset Cell) (hs : FullySymmetric S) (hg : S⊆G) : L (S.image Q)=S := by
    ext p
    constructor
    · intro hL
      obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL).2
      exact (orb S hs p).mp (eq ▸ (orb S hs q).mpr hq)
    · intro hp
      exact Finset.mem_filter.mpr ⟨hg hp,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  have in_grid (S : Finset Cell) (hN : S.card=n) (hc : FaceConnected S)
      (hs : FullySymmetric S) : S⊆G := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := centered_box S hc hs p hp i
    rw [hN] at hh
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    dsimp [h]; omega
  have layers (S : Finset Cell) (hs : FullySymmetric S) : (S.image Q).filter P=S.filter P := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h,hd⟩
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(orb S hs q).mpr hq,hd⟩
    · rintro ⟨hp,hd⟩
      exact ⟨Finset.mem_image.mpr ⟨p,hp,fixed p hd⟩,hd⟩
  change {S : Finset Cell | S.card=n ∧ FaceConnected S ∧ FullySymmetric S}.ncard = C.card
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun S _ => S.image Q)
  · rintro S ⟨hN,hc,hs⟩
    have hg := in_grid S hN hc hs
    have eq := recov S hs hg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_,eq.symm ▸ hc,?_,?_⟩
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨p,hg hp,rfl⟩,?_⟩
      intro hd
      by_cases hz : ((Q p) 0).natAbs=0
      · simp [hz]
      · have hcell := (orb S hs p).mpr hp
        have ab (i : Fin 3) : |Q p i|=|Q p 0| := congrArg (fun z : ℤ => |z|) (hd i)
        have hb := diagonal_radius_bound S hc hs ((Q p) 0).natAbs (Nat.pos_of_ne_zero hz)
          (positive_diagonal_mem S hs (Q p) hcell ab)
        rw [hN] at hb; omega
    · have hv := total (S.image Q) (Finset.image_subset_image hg)
      exact hv.trans ((congrArg Finset.card eq).trans hN)
    · rw [layers S hs,← hN]
      exact number_of_layers S hc hs
    · rw [layers S hs,← hN]
      have hh := volume_congruence S hs
      by_cases hz : (0:Cell)∈S <;> simp [hz] at hh <;> dsimp [P] <;> omega
  · rintro S T ⟨hN,hc,hs⟩ ⟨hM,ht,hts⟩ he
    have z := congrArg L he
    simpa only [recov S hs (in_grid S hN hc hs),recov T hts (in_grid T hM ht hts)] using z
  · intro A hA
    obtain ⟨hK,hw,hc,hm,hr⟩ := Finset.mem_filter.mp hA
    have subs := Finset.mem_powerset.mp hK
    have hL : FullySymmetric (L A) := by
      intro p hp σ b
      obtain ⟨hg,hp⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨Gsym p hg σ b,?_⟩
      rw [show Q (fun i => if b i then -p (σ i) else p (σ i)) = Q p from
        chamber_representatives.1 p σ b]
      exact hp
    have hw' : (L A).card=n := (total A (fun q hq => (Finset.mem_filter.mp (subs hq)).1)).symm.trans hw
    refine ⟨L A,⟨hw',hc,hL⟩,?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    · intro hq
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (subs hq)).1
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he.symm ▸ hq⟩,he⟩

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334

theorem transform_ne_zero (p : Cell) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (hn : p ≠ 0) : (fun i => if s i then -p (σ i) else p (σ i)) ≠ 0 := by
  intro ht
  apply hn
  funext j
  have hh := congrFun ht (σ.symm j)
  cases hs : s (σ.symm j) <;> simpa [hs] using hh

theorem symmetric_erase {S : Finset Cell} (h : FullySymmetric S) : FullySymmetric (S.erase 0) := by
  intro p hp σ s
  obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hp
  exact Finset.mem_erase.mpr ⟨transform_ne_zero p σ s hn,h p hm σ s⟩

theorem positive_last_exit {S : Finset Cell} {p : Cell} (r : Relation.ReflTransGen (fun a b => a∈S ∧ b∈S ∧ FaceAdjacent a b) 0 p) (hn : p ≠ 0) :
    ∃ e, FaceAdjacent 0 e ∧ Relation.ReflTransGen (fun a b => a∈S.erase 0 ∧ b∈S.erase 0 ∧ FaceAdjacent a b) e p := by
  induction r with
  | refl => exact False.elim (hn rfl)
  | @tail u v r hv ih =>
    by_cases hu : u=0
    · subst u
      exact ⟨v,hv.2.2,.refl⟩
    · obtain ⟨e,he,rr⟩ := ih hu
      exact ⟨e,he,rr.tail ⟨Finset.mem_erase.mpr ⟨hu,hv.1⟩,
        Finset.mem_erase.mpr ⟨hn,hv.2.1⟩,hv.2.2⟩⟩

set_option maxHeartbeats 4000000 in
/-- A path from an axis to a cell with a tied largest coordinate connects two axes.
Signed permutations then reconnect the entire complement of the origin.
The path argument is adapted from the merged first reduction, lines 350–461. -/
theorem tied_maximum_connects {S : Finset Cell} (h : FullySymmetric S) (hc : FaceConnected S)
    (hz : (0:Cell) ∈ S) {p : Cell} (hp : p ∈ S.erase 0)
    (htie : ∀ i : Fin 3, ¬(∀ j : Fin 3, j ≠ i → |p j| < |p i|)) :
    FaceConnected (S.erase 0) := by
  classical
  let Step (S : Finset Cell) (x y : Cell) : Prop := x ∈ S ∧ y ∈ S ∧ FaceAdjacent x y
  let Reach (S : Finset Cell) : Cell → Cell → Prop := Relation.ReflTransGen (Step S)

  let signed (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (x : Cell) : Cell :=
    fun j => if s j then -x (σ j) else x (σ j)

  have adj_image (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) {x y : Cell}
      (ha : FaceAdjacent x y) : FaceAdjacent (signed s σ x) (signed s σ y) := by
    obtain ⟨i,hi,ht⟩ := ha
    refine ⟨σ.symm i,?_,?_⟩
    · cases hs : s (σ.symm i) <;> simp [signed,hs,neg_add_eq_sub,abs_sub_comm,hi] at *
    · intro j hj
      have he := ht (σ j) (fun eq => hj <| σ.injective (by simpa using eq))
      simp [signed,he]

  have reach_image {S : Finset Cell} (h : FullySymmetric S)
      (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) {x y : Cell} (r : Reach S x y) :
      Reach S (signed s σ x) (signed s σ y) :=
    r.lift (signed s σ) (fun _ _ ⟨hx,hy,ha⟩ => ⟨h _ hx σ s,h _ hy σ s,adj_image s σ ha⟩)

  let axis (i : Fin 3) (s : ℤ) : Cell := fun j => if j=i then s else 0

  have adj_axis {p : Cell} (h : FaceAdjacent 0 p) : ∃ i s, (s=1 ∨ s = -1) ∧ p=axis i s := by
    obtain ⟨i,hi,hr⟩ := h
    have hs : |p i| = 1 := by simpa using hi
    refine ⟨i,p i,by rcases le_total 0 (p i) with hu | hu <;> simp [abs_of_nonneg,abs_of_nonpos,hu] at hs <;> omega,?_⟩
    funext j
    by_cases he : j=i
    · simp [axis,he]
    · simpa [axis,he] using (hr j he).symm

  let Dom (i : Fin 3) (x : Cell) : Prop := ∀ j, j ≠ i → |x j| < |x i|

  have grad {i j : Fin 3} (hij : i≠j) {x y : Cell} (ha : FaceAdjacent x y) :
      |x i| - |x j| ≤ |y i| - |y j| + 1 := by
    obtain ⟨k,hk,oth⟩ := ha
    have t := abs_sub_abs_le_abs_sub (x k) (y k)
    have u := abs_sub_abs_le_abs_sub (y k) (x k)
    rw [abs_sub_comm (y k) (x k)] at u
    by_cases hi : i=k
    · subst k
      rw [oth j hij.symm]
      omega
    by_cases hj : j=k
    · subst k
      rw [oth i hi]
      omega
    rw [oth i hi,oth j hj]
    omega

  have crossing {S : Finset Cell} {i : Fin 3} {x y : Cell} (r : Reach S x y)
      (hx : Dom i x) (hy : ¬Dom i y) :
      ∃ w j, j≠i ∧ |w i|=|w j| ∧ Reach S x w := by
    induction r with
    | refl => contradiction
    | @tail u v prev last ih =>
      by_cases h : Dom i u
      · simp only [Dom,not_forall] at hy
        obtain ⟨j,ne,hh⟩ := hy
        have a := h j ne
        have g := grad ne.symm last.2.2
        exact ⟨v,j,ne,by omega,prev.tail last⟩
      · exact ih h

  have perm_two : ∀ (i j u v : Fin 3), i≠j → u≠v →
      ∃ σ : Equiv.Perm (Fin 3), σ u=i ∧ σ v=j := by decide

  have axis_signed (s : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (u i : Fin 3)
      (hi : σ u=i) (t : ℤ) : signed s σ (axis i t) = axis u (if s u then -t else t) := by
    funext j
    by_cases eq : j=u
    · subst j
      simp [signed,axis,hi]
    · have ne : σ j ≠ i := fun h => eq (σ.injective (h.trans hi.symm))
      simp [signed,axis,ne,eq]

  have move_pair {S : Finset Cell} (h : FullySymmetric S) {i j : Fin 3} {s t : ℤ}
      (hi : i≠j) (hs : s=1 ∨ s = -1) (ht : t=1 ∨ t= -1)
      (r : Reach S (axis i s) (axis j t)) (u v : Fin 3) (a b : ℤ)
      (hu : u≠v) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
      Reach S (axis u a) (axis v b) := by
    obtain ⟨σ,h1,h2⟩ := perm_two i j u v hi hu
    let f := fun l : Fin 3 => if l=u then decide (s≠a) else decide (t≠b)
    have rr := reach_image h f σ r
    rw [axis_signed f σ u i h1,axis_signed f σ v j h2] at rr
    have e1 : (if f u then -s else s)=a := by
      rcases hs with rfl|rfl <;> rcases ha with rfl|rfl <;> simp [f]
    have e2 : (if f v then -t else t)=b := by
      rcases ht with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [f,hu.symm]
    rwa [e1,e2] at rr

  have fixed_swap {S : Finset Cell} (h : FullySymmetric S) {i j : Fin 3} {s : ℤ}
      {w : Cell} (_hne : j≠i) (he : |w i|=|w j|) (r : Reach S (axis i s) w) :
      ∃ t, (t=s ∨ t= -s) ∧ Reach S (axis i s) (axis j t) := by
    let σ := Equiv.swap i j
    let f := fun l : Fin 3 => decide (w i≠w j ∧ (l=i ∨ l=j))
    have hw : signed f σ w=w := by
      funext l
      have hh := abs_eq_abs.mp he
      by_cases li : l=i
      · subst l
        by_cases eq : w i=w j <;> simp [signed,σ,f,eq] ; omega
      by_cases lj : l=j
      · subst l
        by_cases eq : w i=w j <;> simp [signed,σ,f,eq] ; omega
      simp [signed,σ,f,Equiv.swap_apply_of_ne_of_ne li lj,li,lj]
    have rr := reach_image h f σ r
    rw [hw,axis_signed f σ j i (Equiv.swap_apply_right _ _)] at rr
    exact ⟨_,by split <;> simp, r.trans (reach_symmetric rr)⟩

  let R := S.erase 0
  have hs := symmetric_erase h
  have exit (x : Cell) (hx : x ∈ R) :
      ∃ i s, (s=1 ∨ s= -1) ∧ Reach R (axis i s) x := by
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
    obtain ⟨e,he,rr⟩ := positive_last_exit (hc.2 0 hz x hm) ne
    obtain ⟨i,s,sg,rfl⟩ := adj_axis he
    exact ⟨i,s,sg,rr⟩
  obtain ⟨i,s,sg,rr⟩ := exit p hp
  have hd : Dom i (axis i s) := by
    intro j hj
    rcases sg with rfl|rfl <;> simp [axis,hj]
  obtain ⟨w,j,ne,tie,rw'⟩ := crossing rr hd (htie i)
  obtain ⟨t,ht,rt⟩ := fixed_swap hs ne tie rw'
  have st : t=1 ∨ t= -1 := by omega
  have links (u v : Fin 3) (a b : ℤ) (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) :
      Reach R (axis u a) (axis v b) := by
    by_cases uv : u=v
    · subst v
      obtain ⟨z,hz'⟩ := exists_ne u
      exact (move_pair hs ne.symm sg st rt u z a 1 hz'.symm sa (Or.inl rfl)).trans
        (move_pair hs ne.symm sg st rt z u 1 b hz' (Or.inl rfl) sb)
    · exact move_pair hs ne.symm sg st rt u v a b uv sa sb
  refine ⟨⟨p,hp⟩,?_⟩
  intro x hx y hy
  obtain ⟨u,a,sa,ra⟩ := exit x hx
  obtain ⟨v,b,sb,rb⟩ := exit y hy
  exact ((reach_symmetric ra).trans (links u v a b sa sb)).trans rb
end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334
open scoped Classical

/-- Glue the signed permutations of a rooted arm at the origin. Its stabilizer
condition ensures that the positive first-coordinate sector of the result is
exactly the original arm. -/
theorem arm_realization (A : Finset Cell) (he : (![1,0,0] : Cell)∈A) (hc : FaceConnected A)
    (hw : ∀ p∈A, ∀ j : Fin 3, j≠0 → |p j| < p 0)
    (inv : ∀ p∈A, ∀ σ : Equiv.Perm (Fin 3), σ 0=0 → ∀ b : Fin 3 → Bool, b 0=false →
      (fun j => if b j then -p (σ j) else p (σ j))∈A) :
    ∃ S : Finset Cell, S.card=6*A.card+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
      (∀ p∈S, p≠0 → ∃ i : Fin 3, ∀ j, j≠i → |p j| < |p i|) ∧
      S.filter (fun p => ∀ j : Fin 3, j≠0 → |p j|<p 0) = A := by
  classical
  let W (p : Cell) := ∀ j : Fin 3, j≠0 → |p j|<p 0
  let T (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → Bool) (p : Cell) : Cell :=
    fun j => if b j then -p (σ j) else p (σ j)
  let S := insert (0:Cell) ((Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool))).biUnion
    (fun t => A.image (T t.1 t.2)))
  have mem (p : Cell) : p∈S ↔ p=0 ∨ ∃ σ b q, q∈A ∧ T σ b q=p := by
    simp [S,Finset.mem_biUnion,Finset.mem_image]
  have hz : (0:Cell)∈S := (mem _).mpr (Or.inl rfl)
  have image (p : Cell) (hp : p∈A) (σ) (b) : T σ b p∈S := (mem _).mpr (.inr ⟨σ,b,p,hp,rfl⟩)
  have ab (σ b p i) : |T σ b p i|=|p (σ i)| := by
    cases h : b i <;> simp [T,h]
  have trans0 (σ b) : T σ b 0 = 0 := by funext j; cases h : b j <;> simp [T,h]
  have sym : FullySymmetric S := by
    intro p hp τ c
    rcases (mem _).mp hp with rfl | ⟨σ,b,q,hq,rfl⟩
    · change T τ c 0∈S
      rw [trans0]; exact hz
    · let d (i : Fin 3) := Bool.xor (c i) (b (τ i))
      have comp : T τ c (T σ b q) = T (τ.trans σ) d q := by
        funext i
        cases h : c i <;> cases h' : b (τ i) <;> simp [T,d,h,h']
      change T τ c (T σ b q)∈S
      rw [comp]; exact image q hq _ _
  have pos (q : Cell) (w : W q) : 0<q 0 := (abs_nonneg _).trans_lt (w 1 (by decide))
  have dom (σ b q) (w : W q) :
      ∀ j : Fin 3, j≠σ.symm 0 → |T σ b q j| < |T σ b q (σ.symm 0)| := by
    intro j hj
    rw [ab,ab,σ.apply_symm_apply,abs_of_pos (pos q w)]
    apply w
    exact fun eq => hj (σ.injective (eq.trans (σ.apply_symm_apply 0).symm))
  have all (p : Cell) (hp : p∈S) (hn : p≠0) :
      ∃ i : Fin 3, ∀ j, j≠i → |p j| < |p i| := by
    obtain ⟨σ,b,q,hq,rfl⟩ := ((mem p).mp hp).resolve_left hn
    exact ⟨_,dom σ b q (hw q hq)⟩
  have sect : S.filter W=A := by
    ext p
    constructor
    · intro h
      obtain ⟨hs,w⟩ := Finset.mem_filter.mp h
      rcases (mem p).mp hs with rfl | ⟨σ,b,q,hq,rfl⟩
      · have hh := pos 0 w
        simp at hh
      · have qpos := pos q (hw q hq)
        have ppos := pos (T σ b q) w
        have v : σ.symm 0=0 := by
          by_contra ne
          have h1 := dom σ b q (hw q hq) 0 (Ne.symm ne)
          have h2 := w _ ne
          rw [abs_of_pos ppos] at h1
          omega
        have s0 : σ 0=0 := by simpa only [v] using σ.apply_symm_apply (0:Fin 3)
        have b0 : b 0=false := by
          cases hb : b 0
          · rfl
          · simp [T,hb,s0] at ppos
            omega
        exact inv q hq σ s0 b b0
    · intro hp
      have hs := image p hp (Equiv.refl _) (fun _ => false)
      have hi : T (Equiv.refl _) (fun _ => false) p=p := rfl
      exact Finset.mem_filter.mpr ⟨hi ▸ hs,hw p hp⟩
  have adj (σ b) {p q : Cell} (ha : FaceAdjacent p q) :
      FaceAdjacent (T σ b p) (T σ b q) := by
    obtain ⟨i,hi,hr⟩ := ha
    refine ⟨σ.symm i,?_,?_⟩
    · cases h : b (σ.symm i) <;> simp [T,h,neg_add_eq_sub,abs_sub_comm,hi] at *
    · intro j hj
      have hh := hr (σ j) (fun eq => hj (σ.injective (eq.trans (σ.apply_symm_apply i).symm)))
      simp [T,hh]
  let e : Cell := ![1,0,0]
  have adjacent : FaceAdjacent 0 e := by
    refine ⟨0,by decide,?_⟩
    intro j hj
    fin_cases j <;> first | contradiction | decide
  let R (p q : Cell) := p∈S ∧ q∈S ∧ FaceAdjacent p q
  have from0 (p : Cell) (hp : p∈S) : Relation.ReflTransGen R 0 p := by
    rcases (mem p).mp hp with rfl | ⟨σ,b,q,hq,rfl⟩
    · exact .refl
    · have hh := adj σ b adjacent
      rw [trans0] at hh
      have r := (hc.2 e he q hq).lift (p:=R) (T σ b) (fun _ _ h =>
        show R _ _ from ⟨image _ h.1 σ b,image _ h.2.1 σ b,adj σ b h.2.2⟩)
      exact (Relation.ReflTransGen.single (r:=R) ⟨hz,image e he σ b,hh⟩).trans r
  have con : FaceConnected S := ⟨⟨0,hz⟩,fun p hp q hq => (reach_symmetric (from0 p hp)).trans (from0 q hq)⟩
  have card := (arm_encoding S sym hz all).1
  change S.card=6*(S.filter W).card+1 at card
  rw [sect] at card
  exact ⟨S,card,con,sym,all,sect⟩

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334
open scoped Classical

theorem odd_has_center {S : Finset Cell} (hs : FullySymmetric S) (hn : S.card % 2=1) :
    (0:Cell)∈S := by
  by_contra h
  have hc := volume_congruence S hs
  simp only [if_neg h,zero_add] at hc
  omega

/-- Restriction to the positive first axis determines a detached polycube and
divides its noncentral volume by six. The image belongs to a finite family of
connected sets of k cells rooted at the first unit vector. -/
theorem arm_count_eq (k : ℕ) (hk : 0 < k) :
    {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, p ≠ 0 → ∃ i : Fin 3, ∀ j, j ≠ i → |p j| < |p i|}.ncard =
    {A : Finset Cell | A.card = k ∧ (![1,0,0] : Cell) ∈ A ∧ FaceConnected A ∧
      (∀ p ∈ A, ∀ j : Fin 3, j ≠ 0 → |p j| < p 0) ∧
      ∀ p ∈ A, ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → ∀ b : Fin 3 → Bool,
        b 0 = false → (fun j => if b j then -p (σ j) else p (σ j)) ∈ A}.ncard := by
  classical
  let W (p : Cell) := ∀ j : Fin 3, j ≠ 0 → |p j| < p 0
  let f (S : Finset Cell) := S.filter W
  refine Set.ncard_congr (fun S _ => f S) ?_ ?_ ?_
  · rintro S ⟨hN,hc,hs,hd⟩
    have hz := odd_has_center hs (by omega)
    have hG := arm_geometry S hs hc hz (by omega) hd
    have hE := (arm_encoding S hs hz hd).1
    change S.card=6*(f S).card+1 at hE
    exact ⟨by omega,hG.1,hG.2.1,fun p hp => (Finset.mem_filter.mp hp).2,hG.2.2⟩
  · rintro S T ⟨hN,hc,hs,hd⟩ ⟨hM,ht,hts,htd⟩ he
    have eS := (arm_encoding S hs (odd_has_center hs (by omega)) hd).2
    have eT := (arm_encoding T hts (odd_has_center hts (by omega)) htd).2
    ext q
    rw [eS q,eT q]
    change (q = 0 ∨ ∃ (i : Fin 3) (b : Bool) (p : Cell), p∈f S ∧
      q=fun j => if b then -p (Equiv.swap i 0 j) else p (Equiv.swap i 0 j)) ↔ _
    rw [he]
  · rintro A ⟨hN,he,hc,hw,hs⟩
    obtain ⟨S,hM,con,sym,dom,eq⟩ := arm_realization A he hc hw hs
    exact ⟨S,⟨by omega,con,sym,dom⟩,eq⟩

end OMA.PolycubeShell

namespace OMA.PolycubeShell
open OMA.S_oeis_a377334
open scoped Classical

theorem finite_shapes (n : ℕ) :
    {S : Finset Cell | S.card=n ∧ FaceConnected S ∧ FullySymmetric S}.Finite := by
  classical
  let box := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n:ℤ)) (n:ℤ))
  apply box.powerset.finite_toSet.subset
  rintro S ⟨hN,hc,hs⟩
  apply Finset.mem_powerset.mpr
  intro p hp
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := centered_box S hc hs p hp i
  rw [hN] at hh
  exact Finset.mem_Icc.mpr (abs_le.mp (by omega : |p i|≤(n:ℤ)))

/-- Compare successive even and odd orders by removing the origin. The removable
sets inject into even sets meeting the first shell. Each remaining set encodes
one positive-axis arm, so this second class is empty unless six divides m. -/
theorem odd_step_from_arms
    (bound : ∀ k : ℕ, 11 ≤ k → {A : Finset Cell | A.card = k ∧ (![1,0,0] : Cell) ∈ A ∧ FaceConnected A ∧
      (∀ p ∈ A, ∀ j : Fin 3, j ≠ 0 → |p j| < p 0) ∧
      ∀ p ∈ A, ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → ∀ b : Fin 3 → Bool,
        b 0 = false → (fun j => if b j then -p (σ j) else p (σ j)) ∈ A}.ncard ≤ {S : Finset Cell | S.card=6*k ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, ¬FaceAdjacent 0 p}.ncard)
    (m : ℕ) (hm : 62 ≤ m) (even : 2 ∣ m) :
    polycubeCount (m+1) ≤ polycubeCount m := by
  classical
  let F (n : ℕ) : Set (Finset Cell) := {S | S.card=n ∧ FaceConnected S ∧ FullySymmetric S}
  let R : Set (Finset Cell) := {S | FaceConnected (S.erase 0)}
  let N : Set (Finset Cell) := {S | ∃ p ∈ S, FaceAdjacent 0 p}
  have fin (n : ℕ) : (F n).Finite := finite_shapes n
  have rem : (F (m+1) ∩ R).ncard ≤ (F m ∩ N).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun S : Finset Cell => S.erase 0) ?_ ?_ ((fin m).inter_of_left _)
    · rintro S ⟨⟨hN,hc,hs⟩,hr⟩
      have hz := odd_has_center hs (by omega)
      have hn : (S.erase 0).card=m := by rw [Finset.card_erase_of_mem hz,hN]; omega
      refine ⟨⟨hn,hr,symmetric_erase hs⟩,?_⟩
      obtain ⟨v,hv⟩ := (show FaceConnected (S.erase 0) from hr).1
      obtain ⟨hv0,hvS⟩ := Finset.mem_erase.mp hv
      obtain ⟨e,he,rr⟩ := positive_last_exit (hc.2 0 hz v hvS) hv0
      refine ⟨e,?_,he⟩
      rcases rr.cases_head with rfl | ⟨_,hw,_⟩
      · exact hv
      · exact hw.1
    · rintro S ⟨⟨hS,-,hs⟩,-⟩ T ⟨⟨hT,-,ht⟩,-⟩ he
      have sz := odd_has_center hs (by omega)
      have tz := odd_has_center ht (by omega)
      simpa [Finset.insert_erase sz,Finset.insert_erase tz] using congrArg (insert 0) he
  have dom (S : Finset Cell) (hS : S ∈ F (m+1) \ R) :
      ∀ p∈S, p≠0 → ∃ i : Fin 3, ∀ j : Fin 3, j≠i → |p j| < |p i| := by
    obtain ⟨⟨hN,hc,hs⟩,hr⟩ := hS
    intro p hp hn
    by_contra h
    apply hr
    apply tied_maximum_connects hs hc (odd_has_center hs (by omega)) (Finset.mem_erase.mpr ⟨hn,hp⟩)
    exact fun i hi => h ⟨i,hi⟩
  have exc : (F (m+1) \ R).ncard ≤ (F m \ N).ncard := by
    by_cases mult : 6 ∣ m
    · obtain ⟨k,rfl⟩ := mult
      have hk : 11≤k := by omega
      let D : Set (Finset Cell) := {S : Finset Cell | S.card = 6*k+1 ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, p ≠ 0 → ∃ i : Fin 3, ∀ j, j ≠ i → |p j| < |p i|}
      have inclusion : F (6*k+1) \ R ⊆ D := by
        intro S hS
        exact ⟨hS.1.1,hS.1.2.1,hS.1.2.2,dom S hS⟩
      have df : D.Finite := (fin (6*k+1)).subset (fun S hS => ⟨hS.1,hS.2.1,hS.2.2.1⟩)
      have avoid : (F (6*k) \ N) = {S : Finset Cell | S.card=6*k ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, ¬FaceAdjacent 0 p} := by
        ext S
        simp [F,N,and_assoc]
      rw [avoid]
      exact (Set.ncard_le_ncard inclusion df).trans ((arm_count_eq k (by omega)).le.trans (bound k hk))
    · have empty : F (m+1) \ R = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro S hS
        obtain ⟨hN,hc,hs⟩ := hS.1
        have hE := (arm_encoding S hs (odd_has_center hs (by omega)) (dom S hS)).1
        apply mult
        exact ⟨(S.filter fun p => ∀ j : Fin 3, j≠0 → |p j| < p 0).card, by omega⟩
      simp [empty]
  have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard (F (m+1)) R (fin _)
  have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard (F m) N (fin _)
  change (F (m+1)).ncard ≤ (F m).ncard
  omega

end OMA.PolycubeShell

open OMA.S_oeis_a377334
open scoped Classical
namespace OMA.R_oeis_a377334_R2

/-- Compare the finite lists of weighted chamber subsets at even orders and their
odd predecessors. The diagonal radius, number of layers and volume residue are bounded. -/
def H1 : Prop :=
  let C (n : ℕ) :=
    let h := ((n-1)/2 : ℕ)
    let G := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(h:ℤ)) (h:ℤ))
    let Q (p : Cell) := (fun i => |p i|) ∘ Tuple.sort (fun i => |p i|)
    let K := (G.image Q).filter (fun p => (∀ i : Fin 3, p i=p 0) → (p 0).natAbs≤(n+4)/24)
    let weight (q : Cell) := ((Finset.univ : Finset (Equiv.Perm (Fin 3) × (Fin 3 → Bool))).image
      (fun t => (fun i => if t.2 i then -q (t.1 i) else q (t.1 i) : Cell))).card
    (K.powerset.filter fun A =>
      let m := (A.filter fun p => 0<p 0 ∧ ∀ i : Fin 3, p i=p 0).card
      (∑ q ∈ A, weight q)=n ∧
      FaceConnected (G.filter fun p => Q p∈A) ∧ 32*m≤n+12 ∧ n%6=(n%2+8*m)%6).card
  ∀ k : ℕ, 31 ≤ k → (C (2*k-1) < C (2*k) ↔ 3 ∣ k)

/-- Compare rooted k-cell sectors about one oriented axis with the 6k-cell
symmetric polycubes that avoid the six neighbors of the origin. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    {A : Finset Cell | A.card = k ∧ (![1,0,0] : Cell) ∈ A ∧ FaceConnected A ∧
      (∀ p ∈ A, ∀ j : Fin 3, j ≠ 0 → |p j| < p 0) ∧
      ∀ p ∈ A, ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → ∀ b : Fin 3 → Bool,
        b 0 = false → (fun j => if b j then -p (σ j) else p (σ j)) ∈ A}.ncard ≤
    {S : Finset Cell | S.card=6*k ∧ FaceConnected S ∧ FullySymmetric S ∧
      ∀ p ∈ S, ¬FaceAdjacent 0 p}.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377334.main := by
  intro e h n hn
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have ne : n=2*k := by omega
    rw [ne,OMA.PolycubeShell.count_chamber (2*k-1),OMA.PolycubeShell.count_chamber (2*k)]
    exact (e k (by omega)).trans (by omega)
  · have ne : n=2*k+1 := by omega
    have cmp := OMA.PolycubeShell.odd_step_from_arms h (2*k) (by omega) (by omega)
    rw [ne]
    simp only [Nat.add_sub_cancel]
    omega

end OMA.R_oeis_a377334_R2
