import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

/-!
# Seymour self-minors for graphs containing a linked strip

Each layer has a connected, disjoint crossing set for each rail. The exits of one
layer are joined to the corresponding entrances of the next. A marked minor between
selected layers lets us absorb every skipped crossing set and build a proper
self-minor. The construction fixes any prescribed finite prefix, and the rest of
the ambient graph may be arbitrary.

Uniformly bounded finite layers need only finite pigeonhole. A fixed finite set
of exterior vertices may have arbitrary neighbours throughout the strip; local
labels preserve those adjacency traces. Layers built by subdividing finitely many
paths can have unbounded order. Comparisons of their length vectors use Dickson's
lemma, and the connected fibres are explicit. This includes ladders with any
prescribed sequence of rung lengths.

Higman's lemma also handles finite vertex labels throughout the subdivided paths.
An order-preserving embedding of each label word gives connected interval fibres.
Consequently the ports may be interior vertices, and finitely many exterior
vertices may each have an arbitrary neighbourhood through all the layers, even
with unbounded subdivision lengths.

For arbitrary finite layers, the Lean implication uses an explicit finite labelled
minor theorem. Robertson and Seymour's Graph Minors XXIII, Theorem 1.7, supplies
this input in the literature. The label of a vertex records the full set of its
terminal roles and, when needed, its incident exceptional outside vertices.

* Problem statement: https://openproblemgarden.org/op/seymours_self_minor_conjecture
* Finite labelled minor theorem: https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf#page=5
* One-root precursor: project notes 1028536 and 1028736.
-/

namespace LinkedStrip
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

structure Strip (P : Type*) (V : ℕ → Type*) where
  bag : (i : ℕ) → SimpleGraph (V i)
  enter : (i : ℕ) → P → V i
  leave : (i : ℕ) → P → V i
  route : (i : ℕ) → P → Set (V i)
  conn : ∀ i t, ((bag i).induce (route i t)).Connected
  disjoint : ∀ i, Pairwise fun s t => Disjoint (route i s) (route i t)
  enter_mem : ∀ i t, enter i t ∈ route i t
  leave_mem : ∀ i t, leave i t ∈ route i t

namespace Strip
variable {P : Type*} {V : ℕ → Type*} (L : Strip P V)

inductive Along : (Σ i, V i) → (Σ i, V i) → Prop where
  | within {i : ℕ} {x y : V i} : (L.bag i).Adj x y → Along ⟨i,x⟩ ⟨i,y⟩
  | up (i : ℕ) (t : P) : Along ⟨i,L.leave i t⟩ ⟨i+1,L.enter (i+1) t⟩
  | down (i : ℕ) (t : P) : Along ⟨i+1,L.enter (i+1) t⟩ ⟨i,L.leave i t⟩

def graph : SimpleGraph (Σ i, V i) where
  Adj := L.Along
  symm := ⟨fun {x y} h => by cases h with
    | within e => exact .within e.symm
    | up i t => exact .down i t
    | down i t => exact .up i t⟩
  loopless := ⟨by
    rintro ⟨i,x⟩ h
    cases h with
    | within e => exact e.ne rfl⟩

/-- A branch model between two individual layers that carries every marked
entrance and exit to a branch set containing its corresponding mark. -/
def MarkedMinor (i j : ℕ) : Prop :=
  ∃ C : V i → Set (V j), (∀ x, ((L.bag j).induce (C x)).Connected) ∧
    (Pairwise fun x y => Disjoint (C x) (C y)) ∧
    (∀ x y, (L.bag i).Adj x y → ∃ a ∈ C x, ∃ b ∈ C y, (L.bag j).Adj a b) ∧
    (∀ t, L.enter j t ∈ C (L.enter i t)) ∧ (∀ t, L.leave j t ∈ C (L.leave i t))

/-- Assign each intervening rail to the corresponding exit vertex of the preceding
selected layer. Strict inequalities keep the routing sets off the two selected layers. -/
def branch (φ : ℕ → ℕ) (C : (i : ℕ) → V i → Set (V (φ i)))
    (v : Σ i, V i) : Set (Σ i, V i) :=
  (Sigma.mk (φ v.1) '' C v.1 v.2) ∪
    {z | φ v.1 < z.1 ∧ z.1 < φ (v.1+1) ∧
      ∃ t, v.2 = L.leave v.1 t ∧ z.2 ∈ L.route z.1 t}

variable {φ : ℕ → ℕ} {C : (i : ℕ) → V i → Set (V (φ i))}

theorem levels (mono : StrictMono φ) {i : ℕ} {x : V i} {z : Σ k, V k}
    (h : z ∈ L.branch φ C ⟨i,x⟩) : φ i ≤ z.1 ∧ z.1 < φ (i+1) := by
  rcases h with ⟨a,ha,rfl⟩ | ⟨lo,hi,_⟩
  · exact ⟨le_rfl,mono (Nat.lt_succ_self i)⟩
  · exact ⟨lo.le,hi⟩

theorem unique_in_level (disj : ∀ i, Pairwise fun x y => Disjoint (C i x) (C i y))
    {i : ℕ} {x y : V i} {z : Σ k, V k}
    (hx : z ∈ L.branch φ C ⟨i,x⟩) (hy : z ∈ L.branch φ C ⟨i,y⟩) : x=y := by
  rcases hx with ⟨a,ha,az⟩|⟨lo,hi,t,xt,ht⟩ <;>
    rcases hy with ⟨b,hb,bz⟩|⟨lo',hi',s,ys,hs⟩
  · have e := sigma_mk_injective (az.trans bz.symm)
    by_contra ne
    exact Set.disjoint_left.mp (disj i ne) ha (e.symm ▸ hb)
  · have e : φ i = z.1 := congrArg Sigma.fst az
    exact (Nat.lt_irrefl _ (e ▸ lo')).elim
  · have e : φ i = z.1 := congrArg Sigma.fst bz
    exact (Nat.lt_irrefl _ (e ▸ lo)).elim
  · have e : t=s := by
      by_contra ne
      exact Set.disjoint_left.mp (L.disjoint z.1 ne) ht hs
    exact xt.trans ((congrArg (L.leave i) e).trans ys.symm)

def liftLocal (i : ℕ) (x : V i) :
    (L.bag (φ i)).induce (C i x) →g L.graph.induce (L.branch φ C ⟨i,x⟩) :=
  ⟨fun a => ⟨⟨φ i,a.val⟩,Or.inl ⟨_,a.property,rfl⟩⟩,fun e => Along.within e⟩

def liftRoute (i k : ℕ) (t : P) (lo : φ i < k) (hi : k < φ (i+1)) :
    (L.bag k).induce (L.route k t) →g L.graph.induce (L.branch φ C ⟨i,L.leave i t⟩) :=
  ⟨fun a => ⟨⟨k,a.val⟩,Or.inr ⟨lo,hi,t,rfl,a.property⟩⟩,fun e => Along.within e⟩

/-- Inside one global branch, the selected exit reaches every subsequent exit of
that rail up to the next selected layer. -/
theorem along_route (marked : ∀ i t, L.leave (φ i) t ∈ C i (L.leave i t))
    (i k : ℕ) (t : P) (lo : φ i ≤ k) (hi : k < φ (i+1)) :
    let S := L.branch φ C ⟨i,L.leave i t⟩
    ∃ a b : S, a.val = ⟨φ i,L.leave (φ i) t⟩ ∧ b.val = ⟨k,L.leave k t⟩ ∧
      (L.graph.induce S).Reachable a b := by
  let S := L.branch φ C ⟨i,L.leave i t⟩
  induction k,lo using Nat.le_induction with
  | base =>
    let a : S := ⟨_,Or.inl ⟨_,marked i t,rfl⟩⟩
    exact ⟨a,a,rfl,rfl,Reachable.rfl⟩
  | succ k hk ih =>
    obtain ⟨a,b,ha,hb,ab⟩ := ih (by omega)
    let inc := L.liftRoute (C:=C) i (k+1) t (by omega) hi
    let en : L.route (k+1) t := ⟨_,L.enter_mem _ _⟩
    let ex : L.route (k+1) t := ⟨_,L.leave_mem _ _⟩
    have cross : (L.graph.induce S).Adj b (inc en) := by
      change L.Along b.val ⟨k+1,L.enter (k+1) t⟩
      rw [hb]
      exact .up k t
    exact ⟨a,inc ex,ha,rfl,ab.trans (cross.reachable.trans (((L.conn _ _).preconnected en ex).map inc))⟩

theorem branch_connected (conn : ∀ i x, ((L.bag (φ i)).induce (C i x)).Connected)
    (marked : ∀ i t, L.leave (φ i) t ∈ C i (L.leave i t))
    (i : ℕ) (x : V i) : (L.graph.induce (L.branch φ C ⟨i,x⟩)).Connected := by
  let S := L.branch φ C ⟨i,x⟩
  obtain ⟨w⟩ := (conn i x).nonempty
  have path (z : S) : (L.graph.induce S).Reachable (L.liftLocal (C:=C) i x w) z := by
    rcases z.property with ⟨a,ha,az⟩|⟨lo,hi,t,xr,hm⟩
    · let y : C i x := ⟨a,ha⟩
      have he : L.liftLocal (C:=C) i x y=z := Subtype.ext az
      exact he ▸ (((conn i x).preconnected w y).map (L.liftLocal i x))
    · change x=L.leave i t at xr
      subst x
      let r : C i (L.leave i t) := ⟨_,marked i t⟩
      have start := ((conn i _).preconnected w r).map (L.liftLocal i _)
      obtain ⟨a,b,ha,hb,ab⟩ := L.along_route marked i z.val.1 t lo.le hi
      have ha' : a=L.liftLocal (C:=C) i _ r := Subtype.ext ha
      let inc := L.liftRoute (C:=C) i z.val.1 t lo hi
      let ex : L.route z.val.1 t := ⟨_,L.leave_mem _ _⟩
      let dest : L.route z.val.1 t := ⟨z.val.2,hm⟩
      have hb' : b=inc ex := Subtype.ext hb
      have done' : inc dest=z := Subtype.ext rfl
      rw [ha',hb'] at ab
      exact done' ▸ (start.trans (ab.trans (((L.conn _ _).preconnected ex dest).map inc)))
  rw [SimpleGraph.connected_iff]
  exact ⟨fun a b => (path a).symm.trans (path b),⟨L.liftLocal i x w⟩⟩

theorem join_next (mono : StrictMono φ)
    (ent : ∀ i t, L.enter (φ i) t ∈ C i (L.enter i t))
    (out : ∀ i t, L.leave (φ i) t ∈ C i (L.leave i t)) (i : ℕ) (t : P) :
    ∃ a ∈ L.branch φ C ⟨i,L.leave i t⟩,
      ∃ b ∈ L.branch φ C ⟨i+1,L.enter (i+1) t⟩, L.graph.Adj a b := by
  have lt : φ i < φ (i+1) := mono (Nat.lt_succ_self i)
  let k := φ (i+1)-1
  have eq : k+1=φ (i+1) := by dsimp [k]; omega
  have hk : (⟨k,L.leave k t⟩ : Σ j, V j) ∈ L.branch φ C ⟨i,L.leave i t⟩ := by
    by_cases h : k = φ i
    · rw [h]
      exact Or.inl ⟨_,out i t,rfl⟩
    · exact Or.inr ⟨by dsimp [k] at *; omega,by dsimp [k]; omega,t,rfl,L.leave_mem _ _⟩
  refine ⟨_,hk,⟨φ (i+1),L.enter (φ (i+1)) t⟩,Or.inl ⟨_,ent (i+1) t,rfl⟩,?_⟩
  rw [← eq]
  exact .up k t

theorem absorb (mono : StrictMono φ) (conn : ∀ i x, ((L.bag (φ i)).induce (C i x)).Connected)
    (disj : ∀ i, Pairwise fun x y => Disjoint (C i x) (C i y))
    (edge : ∀ i x y, (L.bag i).Adj x y →
      ∃ a ∈ C i x, ∃ b ∈ C i y, (L.bag (φ i)).Adj a b)
    (ent : ∀ i t, L.enter (φ i) t ∈ C i (L.enter i t))
    (out : ∀ i t, L.leave (φ i) t ∈ C i (L.leave i t)) :
    IsSelfMinorModel L.graph (L.branch φ C) := by
  refine ⟨fun ⟨i,x⟩ => L.branch_connected conn out i x,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ ne
    apply Set.disjoint_left.mpr
    intro z hx hy
    have lx := L.levels mono hx
    have ly := L.levels mono hy
    have ord (a b : ℕ) (h : a<b) := mono.monotone (show a+1≤b by omega)
    have eq : i=j := by
      by_contra different
      rcases lt_or_gt_of_ne different with h|h
      · have := ord i j h
        omega
      · have := ord j i h
        omega
    subst j
    exact ne (congrArg (Sigma.mk i) (L.unique_in_level disj hx hy))
  · intro u v e
    cases e with
    | within h =>
      obtain ⟨a,ha,b,hb,h'⟩ := edge _ _ _ h
      exact ⟨_,Or.inl ⟨a,ha,rfl⟩,_,Or.inl ⟨b,hb,rfl⟩,Along.within h'⟩
    | up i t => exact L.join_next mono ent out i t
    | down i t =>
      obtain ⟨a,ha,b,hb,e⟩ := L.join_next mono ent out i t
      exact ⟨b,hb,a,ha,e.symm⟩

theorem gap_is_proper (out : ∀ i t, L.leave (φ i) t ∈ C i (L.leave i t))
    (i : ℕ) (t : P) (gap : φ i+1 < φ (i+1)) : IsProperModel L.graph (L.branch φ C) := by
  refine Or.inr (Or.inl ⟨⟨i,L.leave i t⟩,⟨φ i,L.leave (φ i) t⟩,Or.inl ⟨_,out i t,rfl⟩,
    ⟨φ i+1,L.leave (φ i+1) t⟩,Or.inr ⟨Nat.lt_succ_self (φ i),gap,t,rfl,L.leave_mem _ _⟩,?_⟩)
  intro e
  have h : φ i=φ i+1 := congrArg Sigma.fst e
  omega

theorem marked_of_embedding {i j : ℕ} (g : V i ↪ V j)
    (ent : ∀ t, g (L.enter i t)=L.enter j t) (out : ∀ t, g (L.leave i t)=L.leave j t)
    (edge : ∀ x y, (L.bag i).Adj x y → (L.bag j).Adj (g x) (g y)) : L.MarkedMinor i j := by
  refine ⟨fun x => {g x},?_,fun _ _ ne => Set.disjoint_singleton.mpr (fun e => ne (g.injective e)),
    fun x y e => ⟨_,rfl,_,rfl,edge x y e⟩,fun t => (ent t).symm,fun t => (out t).symm⟩
  intro x
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨g x,rfl⟩⟩⟩
  intro a b
  have eq : a=b := Subtype.ext ((show a.val=g x from a.property).trans
    (show b.val=g x from b.property).symm)
  rw [eq]

/-- Beyond a fixed prefix, every entry is dominated by entries arbitrarily far out. -/
theorem recurrent_tail {K : Type*} {R : K → K → Prop} (wqo : WellQuasiOrdered R) (w : ℕ → K) :
    ∃ N, ∀ i ≥ N, ∀ k : ℕ, ∃ j ≥ k, R (w i) (w j) := by
  classical
  by_contra! bad
  choose pick ge bp using bad
  choose cutoff forbid using bp
  let u : ℕ → ℕ := Nat.rec 0 (fun _ p => max (pick p + 1) (cutoff p))
  have next (n : ℕ) : u (n+1) = max (pick (u n)+1) (cutoff (u n)) := rfl
  have grow : StrictMono (fun n => pick (u n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have r := ge (u (n+1))
    rw [next] at r
    exact lt_of_lt_of_le (Nat.lt_succ_self (pick (u n))) ((le_max_left _ _).trans r)
  obtain ⟨m,n,lt,related⟩ := wqo fun n => w (pick (u n))
  have bound : cutoff (u m) ≤ pick (u (m+1)) := by
    have r := ge (u (m+1))
    rw [next] at r
    exact (le_max_right _ _).trans r
  exact forbid (u m) (pick (u n))
    (bound.trans (grow.monotone (show m+1 ≤ n by omega))) related

/-- A whole word over a reflexive wqo embeds in itself with at least one skipped position. -/
theorem word_gap {K : Type*} {R : K → K → Prop} (wqo : WellQuasiOrdered R)
    (refl : ∀ k, R k k) (w : ℕ → K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, R (w i) (w (φ i))) ∧ ∃ i, φ i+1<φ (i+1) := by
  classical
  obtain ⟨N,tail⟩ := recurrent_tail wqo w
  have avail (i k : ℕ) : ∃ j ≥ k+2, N ≤ i → R (w i) (w j) := by
    by_cases h : N ≤ i
    · obtain ⟨j,le,hr⟩ := tail i h (k+2)
      exact ⟨j,le,fun _ => hr⟩
    · exact ⟨k+2,le_rfl,fun hn => (h hn).elim⟩
  choose pick le hp using avail
  let φ : ℕ → ℕ := Nat.rec 0 (fun i prev => if N ≤ i then pick (i+1) prev else i+1)
  have succ (i : ℕ) : φ (i+1) = if N ≤ i then pick (i+1) (φ i) else i+1 := rfl
  have fixed (i : ℕ) (h : i ≤ N) : φ i=i := by
    cases i with
    | zero => rfl
    | succ i => rw [succ,if_neg (by omega)]
  refine ⟨φ,strictMono_nat_of_lt_succ ?_,?_,N,?_⟩
  · intro i
    rw [succ]
    split_ifs with h
    · have := le (i+1) (φ i)
      omega
    · rw [fixed i (by omega)]
      omega
  · intro i
    cases i with
    | zero => exact refl _
    | succ i =>
      rw [succ]
      split_ifs with h
      · exact hp _ _ (by omega)
      · exact refl _
  · rw [succ,if_pos le_rfl]
    have := le (N+1) (φ N)
    omega

/-- A well-quasi-order on marked layers supplies the skipped subsequence. No finiteness
assumption is needed in the geometric construction itself. -/
theorem wqo_linked_strip [Nonempty P] (ordered : WellQuasiOrdered L.MarkedMinor) :
    ∃ B, IsSelfMinorModel L.graph B ∧ IsProperModel L.graph B := by
  have refl (i : ℕ) : L.MarkedMinor i i := L.marked_of_embedding
    (Function.Embedding.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ _ e => e)
  obtain ⟨φ,mono,h,i,gap⟩ := word_gap ordered refl id
  choose C conn disj edge ent out using h
  exact ⟨_,L.absorb mono conn disj edge ent out,L.gap_is_proper out i (Classical.arbitrary P) gap⟩

private theorem relabel {K : Type*} {U : K → Type*} (G : (a : K) → SimpleGraph (U a))
    (en ex : (a : K) → P → U a) {i j : K} (eq : i=j) :
    ∃ e : U i ≃ U j, (∀ t, e (en i t)=en j t) ∧ (∀ t, e (ex i t)=ex j t) ∧
      ∀ x y, (G i).Adj x y → (G j).Adj (e x) (e y) := by
  subst j
  exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun _ _ h => h⟩

/-- Any finite number of rails and uniformly bounded finite layers suffice, even when
the graph, its terminal positions and its routing sets change arbitrarily from layer to layer. -/
theorem bounded_marked_wqo [Finite P] [(i : ℕ) → Fintype (V i)]
    (B : ℕ) (bound : ∀ i, Fintype.card (V i) ≤ B) : WellQuasiOrdered L.MarkedMinor := by
  classical
  let n (i : ℕ) : Fin (B+1) := ⟨Fintype.card (V i),Nat.lt_succ_iff.mpr (bound i)⟩
  let e (i : ℕ) : V i ≃ Fin (n i).val := Fintype.equivFin (V i)
  let K := (k : Fin (B+1)) × SimpleGraph (Fin k.val) × (P → Fin k.val) × (P → Fin k.val)
  let code (i : ℕ) : K := ⟨n i,(L.bag i).comap (e i).symm,
    fun t => e i (L.enter i t),fun t => e i (L.leave i t)⟩
  have compare {i j : ℕ} (h : code i = code j) : L.MarkedMinor i j := by
    obtain ⟨f,hi,ho,ha⟩ := relabel (U:=fun k : K => Fin k.1.val)
      (fun k => k.2.1) (fun k => k.2.2.1) (fun k => k.2.2.2) h
    let g : V i ≃ V j := ((e i).trans f).trans (e j).symm
    apply L.marked_of_embedding g.toEmbedding
    · intro t
      exact (e j).symm_apply_eq.mpr (hi t)
    · intro t
      exact (e j).symm_apply_eq.mpr (ho t)
    · intro x y hxy
      have h' : ((L.bag i).comap (e i).symm).Adj (e i x) (e i y) := by simpa using hxy
      exact ha _ _ h'
  intro w
  obtain ⟨i,j,h,eq⟩ := Finite.wellQuasiOrdered (α:=K) Eq (fun i => code (w i))
  exact ⟨i,j,h,compare eq⟩

theorem bounded_linked_strip [Finite P] [Nonempty P] [(i : ℕ) → Fintype (V i)]
    (B : ℕ) (bound : ∀ i, Fintype.card (V i) ≤ B) :
    ∃ F, IsSelfMinorModel L.graph F ∧ IsProperModel L.graph F :=
  L.wqo_linked_strip (L.bounded_marked_wqo B bound)

end Strip
end LinkedStrip

namespace LinkedStrip
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

theorem word_gap_fixed {K : Type*} {R : K → K → Prop} (wqo : WellQuasiOrdered R)
    (refl : ∀ k, R k k) (w : ℕ → K) (bound : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, R (w i) (w (φ i))) ∧ (∀ i ≤ bound, φ i=i) ∧ ∃ i, φ i+1<φ (i+1) := by
  classical
  obtain ⟨q,tail⟩ := Strip.recurrent_tail wqo w
  let N := max bound q
  have avail (i k : ℕ) : ∃ j ≥ k+2, N ≤ i → R (w i) (w j) := by
    by_cases h : N ≤ i
    · obtain ⟨j,le,hr⟩ := tail i ((le_max_right bound q).trans h) (k+2)
      exact ⟨j,le,fun _ => hr⟩
    · exact ⟨k+2,le_rfl,fun hn => (h hn).elim⟩
  choose pick le hp using avail
  let φ : ℕ → ℕ := Nat.rec 0 (fun i prev => if N ≤ i then pick (i+1) prev else i+1)
  have succ (i : ℕ) : φ (i+1) = if N ≤ i then pick (i+1) (φ i) else i+1 := rfl
  have fixed (i : ℕ) (h : i ≤ N) : φ i=i := by
    cases i with
    | zero => rfl
    | succ i => rw [succ,if_neg (by omega)]
  refine ⟨φ,strictMono_nat_of_lt_succ ?_,?_,fun i hi => fixed i (hi.trans (le_max_left _ _)),N,?_⟩
  · intro i
    rw [succ]
    split_ifs with h
    · have := le (i+1) (φ i)
      omega
    · rw [fixed i (by omega)]
      omega
  · intro i
    cases i with
    | zero => exact refl _
    | succ i =>
      rw [succ]
      split_ifs with h
      · exact hp _ _ (by omega)
      · exact refl _
  · rw [succ,if_pos le_rfl]
    have := le (N+1) (φ N)
    omega

namespace Strip
variable {P : Type*} {V : ℕ → Type*} (L : Strip P V)

private theorem marked_with_fixed {i j N : ℕ} (h : L.MarkedMinor i j) (he : i ≤ N → i=j) :
    ∃ C : V i → Set (V j), (∀ x, ((L.bag j).induce (C x)).Connected) ∧
      (Pairwise fun x y => Disjoint (C x) (C y)) ∧
      (∀ x y, (L.bag i).Adj x y → ∃ a ∈ C x, ∃ b ∈ C y, (L.bag j).Adj a b) ∧
      (∀ t, L.enter j t ∈ C (L.enter i t)) ∧ (∀ t, L.leave j t ∈ C (L.leave i t)) ∧
      (∀ x, i ≤ N → (⟨i,x⟩ : Σ k, V k) ∈ Sigma.mk j '' C x) := by
  by_cases hi : i ≤ N
  · obtain rfl := he hi
    refine ⟨fun x => {x},?_,fun _ _ ne => Set.disjoint_singleton.mpr ne,
      fun x y edge => ⟨_,rfl,_,rfl,edge⟩,fun _ => rfl,fun _ => rfl,fun x _ => ⟨x,rfl,rfl⟩⟩
    intro x
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨⟨x,rfl⟩⟩⟩
    intro a b
    have eq : a=b := Subtype.ext ((show a.val=x from a.property).trans (show b.val=x from b.property).symm)
    rw [eq]
  · obtain ⟨C,hc,hd,ha,hi',ho⟩ := h
    exact ⟨C,hc,hd,ha,hi',ho,fun _ hin => (hi hin).elim⟩

theorem proper_fixing_prefix [Nonempty P] (ordered : WellQuasiOrdered L.MarkedMinor) (N : ℕ) :
    ∃ B, IsSelfMinorModel L.graph B ∧ IsProperModel L.graph B ∧
      ∀ i ≤ N, ∀ x : V i, (⟨i,x⟩ : Σ k, V k) ∈ B ⟨i,x⟩ := by
  have refl (i : ℕ) : L.MarkedMinor i i := L.marked_of_embedding
    (Function.Embedding.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ _ h => h)
  obtain ⟨φ,mono,models,fixed,i,gap⟩ := word_gap_fixed ordered refl id N
  choose C conn disj edge ent out own using
    fun j => L.marked_with_fixed (models j) (fun h => (fixed j h).symm)
  exact ⟨_,L.absorb mono conn disj edge ent out,L.gap_is_proper out _ (Classical.arbitrary P) gap,
    fun j hj x => Or.inl (own j x hj)⟩

end Strip

/-- Extend a model on the right side of a graph partition, provided every edge across its
attachment boundary can reach the corresponding branch set. All vertices on the left keep singleton branches. -/
theorem extend_over_touched_boundary {A W : Type*} (G : SimpleGraph (A ⊕ W)) (H : SimpleGraph W)
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ H.Adj x y)
    {F : W → Set W} (model : IsSelfMinorModel H F) (proper : IsProperModel H F)
    (touch : ∀ a w, G.Adj (.inl a) (.inr w) → ∃ y ∈ F w, G.Adj (.inl a) (.inr y)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let B : A ⊕ W → Set (A ⊕ W) := Sum.elim (fun a => {Sum.inl a}) (fun w => Sum.inr '' F w)
  have leave (a : A) : B (.inl a) = {.inl a} := rfl
  have enter (w : W) : B (.inr w) = Sum.inr '' F w := rfl
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro v
    cases v with
    | inl a =>
      rw [leave]
      rw [SimpleGraph.connected_iff]
      refine ⟨?_,⟨⟨.inl a,rfl⟩⟩⟩
      intro x y
      have eq : x=y := Subtype.ext ((show x.val=.inl a from x.property).trans
        (show y.val=.inl a from y.property).symm)
      rw [eq]
    | inr w =>
      rw [enter]
      let inc : H.induce (F w) →g G.induce (Sum.inr '' F w) :=
        ⟨fun p => ⟨.inr p.val,p.val,p.property,rfl⟩,
          fun {u v} h => (inner u.val v.val).mpr h⟩
      exact (model.1 w).map inc (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  · intro u v ne
    apply Set.disjoint_left.mpr
    intro z hu hv
    cases u with
    | inl a =>
      obtain rfl : z=.inl a := hu
      cases v with
      | inl b => exact ne hv
      | inr w => obtain ⟨x,_,eq⟩ := hv; cases eq
    | inr w =>
      obtain ⟨x,hx,rfl⟩ := hu
      cases v with
      | inl a => cases (show Sum.inr x = Sum.inl a from hv)
      | inr w' =>
        obtain ⟨y,hy,eq⟩ := hv
        obtain rfl := Sum.inr.inj eq
        exact Set.disjoint_left.mp (model.2.1 (fun e => ne (congrArg Sum.inr e))) hx hy
  · intro u v edge
    cases u with
    | inl a =>
      cases v with
      | inl b => exact ⟨_,rfl,_,rfl,edge⟩
      | inr w =>
        obtain ⟨y,hy,he⟩ := touch a w edge
        exact ⟨_,rfl,_,⟨y,hy,rfl⟩,he⟩
    | inr w =>
      cases v with
      | inl a =>
        obtain ⟨y,hy,he⟩ := touch a w edge.symm
        exact ⟨_,⟨y,hy,rfl⟩,_,rfl,he.symm⟩
      | inr w' =>
        obtain ⟨x,hx,y,hy,xy⟩ := model.2.2 w w' ((inner w w').mp edge)
        exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(inner x y).mpr xy⟩
  · rcases proper with ⟨z,hz⟩|⟨u,x,hx,y,hy,hne⟩|⟨u,v,x,y,ne,hn,hx,hy,xy⟩
    · left
      refine ⟨.inr z,?_⟩
      intro u hu
      cases u with
      | inl a => cases (show Sum.inr z = Sum.inl a from hu)
      | inr w =>
        obtain ⟨x,hx,eq⟩ := hu
        exact hz w (Sum.inr.inj eq ▸ hx)
    · right; left
      exact ⟨.inr u,.inr x,⟨x,hx,rfl⟩,.inr y,⟨y,hy,rfl⟩,fun e => hne (Sum.inr.inj e)⟩
    · right; right
      exact ⟨.inr u,.inr v,.inr x,.inr y,fun e => ne (Sum.inr.inj e),
        fun h => hn ((inner u v).mp h),⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,(inner x y).mpr xy⟩

theorem extend_over_boundary {A W : Type*} (G : SimpleGraph (A ⊕ W)) (H : SimpleGraph W)
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ H.Adj x y)
    {F : W → Set W} (model : IsSelfMinorModel H F) (proper : IsProperModel H F)
    (anchor : ∀ a w, G.Adj (.inl a) (.inr w) → w ∈ F w) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  extend_over_touched_boundary G H inner model proper (fun a w edge => ⟨w,anchor a w edge,edge⟩)

theorem Strip.attached_through_prefix {P A : Type*} {V : ℕ → Type*} [Nonempty P] (L : Strip P V)
    (ordered : WellQuasiOrdered L.MarkedMinor) (N : ℕ) (G : SimpleGraph (A ⊕ (Σ i, V i)))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a (z : Σ i, V i), G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨F,model,proper,fix⟩ := L.proper_fixing_prefix ordered N
  exact extend_over_boundary G L.graph inner model proper (fun a ⟨i,x⟩ edge =>
    fix i (boundary a ⟨i,x⟩ edge) x)

theorem Strip.bounded_attached {P A : Type*} {V : ℕ → Type*} [Finite P] [Nonempty P]
    [(i : ℕ) → Fintype (V i)] (L : Strip P V) (size N : ℕ)
    (bound : ∀ i, Fintype.card (V i) ≤ size) (G : SimpleGraph (A ⊕ (Σ i, V i)))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a (z : Σ i, V i), G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  L.attached_through_prefix (L.bounded_marked_wqo size bound) N G inner boundary

end LinkedStrip

namespace LinkedStrip
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Undirected branch-set conclusion of Robertson and Seymour, Graph Minors XXIII,
Theorem 1.7, for equal labels from a finite alphabet. Orienting each input graph
arbitrarily and then forgetting the orientations gives this form. -/
def FiniteLabelledMinor (K : Type) : Prop :=
  ∀ (U : ℕ → Type) [(i : ℕ) → Finite (U i)] (D : (i : ℕ) → SimpleGraph (U i))
    (label : (i : ℕ) → U i → K), ∃ a b : ℕ, a < b ∧
      ∃ C : U a → Set (U b), (∀ x, ((D b).induce (C x)).Connected) ∧
        (Pairwise fun x y => Disjoint (C x) (C y)) ∧
        (∀ x y, (D a).Adj x y → ∃ x' ∈ C x, ∃ y' ∈ C y, (D b).Adj x' y') ∧
        (∀ x, ∃ y ∈ C x, label a x = label b y)

def Strip.labels {P : Type} {V : ℕ → Type} (L : Strip P V) (i : ℕ) (x : V i) :
    Set (P ⊕ P) := {p | match p with
    | .inl t => L.enter i t = x
    | .inr t => L.leave i t = x}

theorem Strip.wqo_of_labelled_finite_minor {P : Type} {V : ℕ → Type}
    [(i : ℕ) → Finite (V i)] (L : Strip P V) (labelled : FiniteLabelledMinor (Set (P ⊕ P))) :
    WellQuasiOrdered L.MarkedMinor := by
  intro w
  obtain ⟨a,b,lt,C,conn,disj,edge,tags⟩ := labelled
    (fun i => V (w i)) (fun i => L.bag (w i)) (fun i => L.labels (w i))
  refine ⟨a,b,lt,C,conn,disj,edge,?_,?_⟩
  · intro t
    obtain ⟨y,hy,eq⟩ := tags (L.enter (w a) t)
    have mem : Sum.inl t ∈ L.labels (w a) (L.enter (w a) t) := rfl
    rw [eq] at mem
    exact (show L.enter (w b) t=y from mem).symm ▸ hy
  · intro t
    obtain ⟨y,hy,eq⟩ := tags (L.leave (w a) t)
    have mem : Sum.inr t ∈ L.labels (w a) (L.leave (w a) t) := rfl
    rw [eq] at mem
    exact (show L.leave (w b) t=y from mem).symm ▸ hy

/-- The label alphabet is finite for finitely many rails. The finite labelled minor
theorem thus gives the result even with arbitrarily complicated finite layers. -/
theorem Strip.finite_layers_attached {P A : Type} {V : ℕ → Type} [Nonempty P]
    [(i : ℕ) → Finite (V i)] (L : Strip P V) (N : ℕ)
    (labelled : FiniteLabelledMinor (Set (P ⊕ P))) (G : SimpleGraph (A ⊕ (Σ i, V i)))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a (z : Σ i, V i), G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  L.attached_through_prefix (L.wqo_of_labelled_finite_minor labelled) N G inner boundary

end LinkedStrip

namespace LinkedStrip.Subdivision
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- An edge with parameter n has n+1 internal vertices. Direct core edges can be
included separately in the core graph. -/
abbrev Vert (W E : Type*) (len : E → ℕ) := W ⊕ (Σ e : E, Fin (len e+1))

variable {W E : Type*} (core : SimpleGraph W) (first last : E → W) (len : E → ℕ)

inductive PathAdj : Vert W E len → Vert W E len → Prop where
  | core {x y : W} : core.Adj x y → PathAdj (.inl x) (.inl y)
  | enter (e : E) : PathAdj (.inl (first e)) (.inr ⟨e,0⟩)
  | enterRev (e : E) : PathAdj (.inr ⟨e,0⟩) (.inl (first e))
  | exit (e : E) : PathAdj (.inr ⟨e,Fin.last (len e)⟩) (.inl (last e))
  | exitRev (e : E) : PathAdj (.inl (last e)) (.inr ⟨e,Fin.last (len e)⟩)
  | next (e : E) (a b : Fin (len e+1)) : a.val+1=b.val → PathAdj (.inr ⟨e,a⟩) (.inr ⟨e,b⟩)
  | prev (e : E) (a b : Fin (len e+1)) : a.val+1=b.val → PathAdj (.inr ⟨e,b⟩) (.inr ⟨e,a⟩)

def graph : SimpleGraph (Vert W E len) where
  Adj := PathAdj core first last len
  symm := ⟨fun {u v} h => by cases h with
    | core h => exact .core h.symm
    | enter e => exact .enterRev e
    | enterRev e => exact .enter e
    | exit e => exact .exitRev e
    | exitRev e => exact .exit e
    | next e a b h => exact .prev e a b h
    | prev e a b h => exact .next e a b h⟩
  loopless := ⟨by
    rintro (x|⟨e,j⟩) h
    · cases h with
      | core h => exact h.ne rfl
    · cases h with
      | next _ _ _ h => omega
      | prev _ _ _ h => omega⟩

variable {m n : E → ℕ}

/-- On each subdivided edge, absorb the extra host vertices into the last source
internal vertex. Core vertices stay fixed. -/
def fiber (m n : E → ℕ) : Vert W E m → Set (Vert W E n)
  | .inl x => {.inl x}
  | .inr ⟨e,j⟩ => {z | ∃ k : Fin (n e+1), min k.val (m e)=j.val ∧ z=.inr ⟨e,k⟩}

def collapse (m : E → ℕ) : Vert W E n → Vert W E m
  | .inl x => .inl x
  | .inr ⟨e,k⟩ => .inr ⟨e,⟨min k.val (m e),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

theorem collapse_of_mem {u : Vert W E m} {z : Vert W E n} (hz : z ∈ fiber m n u) :
    collapse m z = u := by
  cases u with
  | inl x =>
    obtain rfl : z=.inl x := hz
    rfl
  | inr u =>
    rcases u with ⟨e,j⟩
    obtain ⟨k,h,rfl⟩ := hz
    exact congrArg (fun t => Sum.inr (Sigma.mk e t)) (Fin.ext h)

theorem fiber_disjoint : Pairwise fun u v : Vert W E m => Disjoint (fiber m n u) (fiber m n v) := by
  intro u v ne
  exact Set.disjoint_left.mpr (fun _ hx hy => ne ((collapse_of_mem hx).symm.trans (collapse_of_mem hy)))

theorem fiber_connected (le : ∀ e, m e ≤ n e) (u : Vert W E m) :
    ((graph core first last n).induce (fiber m n u)).Connected := by
  cases u with
  | inl x =>
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨⟨.inl x,rfl⟩⟩⟩
    intro a b
    have e : a=b := Subtype.ext ((show a.val=.inl x from a.property).trans
      (show b.val=.inl x from b.property).symm)
    rw [e]
  | inr u =>
    rcases u with ⟨e,j⟩
    let S := fiber (W:=W) m n (.inr ⟨e,j⟩)
    have hj : j.val ≤ m e := Nat.le_of_lt_succ j.isLt
    have top := le e
    let atPos (k : ℕ) (hk : k ≤ n e) (hm : min k (m e)=j.val) : S :=
      ⟨.inr ⟨e,⟨k,Nat.lt_succ_of_le hk⟩⟩,⟨_,hm,rfl⟩⟩
    let origin := atPos j.val (hj.trans top) (Nat.min_eq_left hj)
    have path (k : ℕ) (low : j.val ≤ k) (hi : k ≤ n e) (hm : min k (m e)=j.val) :
        ((graph core first last n).induce S).Reachable origin (atPos k hi hm) := by
      induction k,low using Nat.le_induction with
      | base => exact Reachable.rfl
      | succ k hk ih =>
        have prev : min k (m e)=j.val := by omega
        apply (ih (by omega) prev).trans
        exact Adj.reachable (PathAdj.next e _ _ rfl)
    have reach (z : S) : ((graph core first last n).induce S).Reachable origin z := by
      obtain ⟨k,hm,he⟩ := z.property
      have lo : j.val ≤ k.val := by omega
      have h := path k.val lo (Nat.le_of_lt_succ k.isLt) hm
      have eq : atPos k.val (Nat.le_of_lt_succ k.isLt) hm=z := Subtype.ext he.symm
      exact eq ▸ h
    rw [SimpleGraph.connected_iff]
    exact ⟨fun a b => (reach a).symm.trans (reach b),⟨origin⟩⟩

theorem fiber_edges (le : ∀ e, m e ≤ n e) {u v : Vert W E m}
    (edge : (graph core first last m).Adj u v) :
    ∃ x ∈ fiber m n u, ∃ y ∈ fiber m n v, (graph core first last n).Adj x y := by
  let head (e : E) : Vert W E n := .inr ⟨e,0⟩
  let tail (e : E) : Vert W E n := .inr ⟨e,Fin.last (n e)⟩
  have hhead (e : E) : head e ∈ fiber m n (.inr ⟨e,0⟩) := ⟨0,by simp,rfl⟩
  have htail (e : E) : tail e ∈ fiber m n (.inr ⟨e,Fin.last (m e)⟩) :=
    ⟨Fin.last (n e),Nat.min_eq_right (le e),rfl⟩
  let lift (e : E) (a : Fin (m e+1)) : Fin (n e+1) :=
    ⟨a.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ a.isLt).trans (le e))⟩
  have hmid (e : E) (a : Fin (m e+1)) :
      (Sum.inr (Sigma.mk e (lift e a)) : Vert W E n) ∈ fiber m n (.inr ⟨e,a⟩) :=
    ⟨_,Nat.min_eq_left (Nat.le_of_lt_succ a.isLt),rfl⟩
  cases edge with
  | core h => exact ⟨_,rfl,_,rfl,.core h⟩
  | enter e => exact ⟨_,rfl,_,hhead e,.enter e⟩
  | enterRev e => exact ⟨_,hhead e,_,rfl,.enterRev e⟩
  | exit e => exact ⟨_,htail e,_,rfl,.exit e⟩
  | exitRev e => exact ⟨_,rfl,_,htail e,.exitRev e⟩
  | next e a b eq => exact ⟨_,hmid e a,_,hmid e b,.next e _ _ eq⟩
  | prev e a b eq => exact ⟨_,hmid e b,_,hmid e a,.prev e _ _ eq⟩

/-- Layer orders can be unbounded. Only the sets of possible core vertices, edge paths
and marked ports are finite. Dickson's lemma compares lengths after all finite data agree. -/
theorem marked_subdivisions_wqo {P : Type*} [Finite W] [Finite E] [Finite P]
    (shapes : ℕ → SimpleGraph W) (starts ends : ℕ → E → W)
    (ins outs : ℕ → P → W) (lengths : ℕ → E → ℕ)
    (L : Strip P (fun i => Vert W E (lengths i)))
    (bags : ∀ i, L.bag i = graph (shapes i) (starts i) (ends i) (lengths i))
    (ent : ∀ i t, L.enter i t = .inl (ins i t)) (out : ∀ i t, L.leave i t = .inl (outs i t)) :
    WellQuasiOrdered L.MarkedMinor := by
  classical
  let K := SimpleGraph W × (E → W) × (E → W) × (P → W) × (P → W)
  let code (i : ℕ) : K := ⟨shapes i,starts i,ends i,ins i,outs i⟩
  have both : WellQuasiOrdered (fun x y : K × (E → ℕ) => x.1 = y.1 ∧ x.2 ≤ y.2) :=
    (Finite.wellQuasiOrdered (α:=K) Eq).prod wellQuasiOrdered_le
  intro w
  obtain ⟨a,b,lt,e,le⟩ := both (fun k => (code (w k),lengths (w k)))
  let i := w a
  let j := w b
  have hg : shapes i=shapes j := congrArg (fun k : K => k.1) e
  have hs : starts i=starts j := congrArg (fun k : K => k.2.1) e
  have ht : ends i=ends j := congrArg (fun k : K => k.2.2.1) e
  have he : ins i=ins j := congrArg (fun k : K => k.2.2.2.1) e
  have hx : outs i=outs j := congrArg (fun k : K => k.2.2.2.2) e
  change lengths i ≤ lengths j at le
  refine ⟨a,b,lt,?_⟩
  change L.MarkedMinor i j
  refine ⟨fiber (lengths i) (lengths j),?_,fiber_disjoint,?_,?_,?_⟩
  · intro x
    rw [bags]
    exact fiber_connected (shapes j) (starts j) (ends j) le x
  · intro x y adj
    rw [bags, hg, hs, ht] at adj
    rw [bags]
    exact fiber_edges (shapes j) (starts j) (ends j) le adj
  · intro t
    simp only [ent,he]
    rfl
  · intro t
    simp only [out,hx]
    rfl

theorem subdivided_end {P A : Type*} [Finite W] [Finite E] [Finite P] [Nonempty P]
    (shapes : ℕ → SimpleGraph W) (starts ends : ℕ → E → W)
    (ins outs : ℕ → P → W) (lengths : ℕ → E → ℕ)
    (L : Strip P (fun i => Vert W E (lengths i)))
    (bags : ∀ i, L.bag i = graph (shapes i) (starts i) (ends i) (lengths i))
    (ent : ∀ i t, L.enter i t = .inl (ins i t)) (out : ∀ i t, L.leave i t = .inl (outs i t))
    (N : ℕ) (G : SimpleGraph (A ⊕ (Σ i, Vert W E (lengths i))))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a (z : Σ i, Vert W E (lengths i)), G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  L.attached_through_prefix (marked_subdivisions_wqo shapes starts ends ins outs lengths L bags ent out)
    N G inner boundary

end LinkedStrip.Subdivision

namespace LinkedStrip
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

def LabelModel {U W K : Type} (D : SimpleGraph U) (H : SimpleGraph W) (f : U → K) (g : W → K) : Prop :=
  ∃ C : U → Set W, (∀ x, (H.induce (C x)).Connected) ∧
    (Pairwise fun x y => Disjoint (C x) (C y)) ∧
    (∀ x y, D.Adj x y → ∃ a ∈ C x, ∃ b ∈ C y, H.Adj a b) ∧
    ∀ x, ∃ y ∈ C x, f x=g y

theorem singleton_connected {W : Type} (H : SimpleGraph W) (x : W) :
    (H.induce {x}).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨x,rfl⟩⟩⟩
  intro a b
  have e : a=b := Subtype.ext ((show a.val=x from a.property).trans (show b.val=x from b.property).symm)
  rw [e]

private theorem label_of_embedding {U W K : Type} {D : SimpleGraph U} {H : SimpleGraph W}
    {f : U → K} {g : W → K} (e : U ↪ W) (adj : ∀ x y, D.Adj x y → H.Adj (e x) (e y))
    (lab : ∀ x, f x=g (e x)) : LabelModel D H f g := by
  exact ⟨fun x => {e x},fun x => singleton_connected H _,fun _ _ h =>
    Set.disjoint_singleton.mpr (fun eq => h (e.injective eq)),
    fun x y h => ⟨_,rfl,_,rfl,adj x y h⟩,fun x => ⟨e x,rfl,lab x⟩⟩

theorem bounded_labels {V : ℕ → Type} {K : Type} [(i : ℕ) → Fintype (V i)] [Finite K]
    (D : (i : ℕ) → SimpleGraph (V i)) (label : (i : ℕ) → V i → K)
    (B : ℕ) (bound : ∀ i, Fintype.card (V i) ≤ B) :
    WellQuasiOrdered (fun i j => LabelModel (D i) (D j) (label i) (label j)) := by
  classical
  let n (i : ℕ) : Fin (B+1) := ⟨Fintype.card (V i),Nat.lt_succ_iff.mpr (bound i)⟩
  let e (i : ℕ) : V i ≃ Fin (n i).val := Fintype.equivFin _
  let Code := (k : Fin (B+1)) × SimpleGraph (Fin k.val) × (Fin k.val → K)
  let code (i : ℕ) : Code := ⟨n i,(D i).comap (e i).symm,fun x => label i ((e i).symm x)⟩
  have transfer {a b : Code} (h : a=b) :
      ∃ t : Fin a.1.val ≃ Fin b.1.val, (∀ x, a.2.2 x=b.2.2 (t x)) ∧
        (∀ x y, a.2.1.Adj x y → b.2.1.Adj (t x) (t y)) := by
    subst b
    exact ⟨Equiv.refl _,fun _ => rfl,fun _ _ h => h⟩
  intro w
  obtain ⟨i,j,lt,he⟩ := Finite.wellQuasiOrdered (α:=Code) Eq (fun k => code (w k))
  obtain ⟨t,lab,edge⟩ := transfer he
  let f := ((e (w i)).trans t).trans (e (w j)).symm
  refine ⟨i,j,lt,label_of_embedding f.toEmbedding ?_ ?_⟩
  · intro x y h
    have h' : ((D (w i)).comap (e (w i)).symm).Adj (e (w i) x) (e (w i) y) := by simpa using h
    exact edge _ _ h'
  · intro x
    have h := lab (e (w i) x)
    change label (w i) ((e (w i)).symm (e (w i) x)) =
      label (w j) ((e (w j)).symm (t (e (w i) x))) at h
    change label (w i) x = label (w j) ((e (w j)).symm (t (e (w i) x)))
    simpa only [Equiv.symm_apply_apply] using h

namespace Strip
variable {P K : Type} {V : ℕ → Type} (L : Strip P V) (color : (i : ℕ) → V i → K)

def decoratedLabel (i : ℕ) (x : V i) : Set (P ⊕ P) × K := (L.labels i x,color i x)

def DecoratedMinor (i j : ℕ) : Prop :=
  LabelModel (L.bag i) (L.bag j) (L.decoratedLabel color i) (L.decoratedLabel color j)

private theorem choose_colored_fixed {i j N : ℕ} (model : L.DecoratedMinor color i j)
    (fixed : i ≤ N → i=j) :
    ∃ C : V i → Set (V j), (∀ x, ((L.bag j).induce (C x)).Connected) ∧
      (Pairwise fun x y => Disjoint (C x) (C y)) ∧
      (∀ x y, (L.bag i).Adj x y → ∃ a ∈ C x, ∃ b ∈ C y, (L.bag j).Adj a b) ∧
      (∀ x, ∃ y ∈ C x, L.decoratedLabel color i x = L.decoratedLabel color j y) ∧
      (∀ x, i ≤ N → (⟨i,x⟩ : Σ k, V k) ∈ Sigma.mk j '' C x) := by
  by_cases hi : i ≤ N
  · obtain rfl := fixed hi
    exact ⟨fun x => {x},fun x => singleton_connected _ _,fun _ _ h => Set.disjoint_singleton.mpr h,
      fun x y edge => ⟨_,rfl,_,rfl,edge⟩,fun x => ⟨x,rfl,rfl⟩,fun x _ => ⟨x,rfl,rfl⟩⟩
  · obtain ⟨C,conn,disj,edge,lab⟩ := model
    exact ⟨C,conn,disj,edge,lab,fun _ h => (hi h).elim⟩

/-- Every original vertex has a representative of its own colour in its branch.
Any specified finite prefix simultaneously retains its original vertices. -/
theorem colored_prefix [Nonempty P] (ordered : WellQuasiOrdered (L.DecoratedMinor color)) (N : ℕ) :
    ∃ B, IsSelfMinorModel L.graph B ∧ IsProperModel L.graph B ∧
      (∀ i ≤ N, ∀ x : V i, (⟨i,x⟩ : Σ k, V k) ∈ B ⟨i,x⟩) ∧
      ∀ i (x : V i), ∃ z ∈ B ⟨i,x⟩, color i x=color z.1 z.2 := by
  have refl (i : ℕ) : L.DecoratedMinor color i i :=
    label_of_embedding (Function.Embedding.refl _) (fun _ _ e => e) (fun _ => rfl)
  obtain ⟨φ,mono,models,fixed,i,gap⟩ := word_gap_fixed ordered refl id N
  choose C conn disj edge tags own using
    fun j => L.choose_colored_fixed color (models j) (fun h => (fixed j h).symm)
  have ent (i : ℕ) (t : P) : L.enter (φ i) t ∈ C i (L.enter i t) := by
    obtain ⟨y,hy,he⟩ := tags i (L.enter i t)
    have eq : L.labels i (L.enter i t) = L.labels (φ i) y := congrArg Prod.fst he
    have mem : Sum.inl t ∈ L.labels i (L.enter i t) := rfl
    rw [eq] at mem
    exact (show L.enter (φ i) t=y from mem).symm ▸ hy
  have out (i : ℕ) (t : P) : L.leave (φ i) t ∈ C i (L.leave i t) := by
    obtain ⟨y,hy,he⟩ := tags i (L.leave i t)
    have eq : L.labels i (L.leave i t) = L.labels (φ i) y := congrArg Prod.fst he
    have mem : Sum.inr t ∈ L.labels i (L.leave i t) := rfl
    rw [eq] at mem
    exact (show L.leave (φ i) t=y from mem).symm ▸ hy
  refine ⟨_,L.absorb mono conn disj edge ent out,L.gap_is_proper out _ (Classical.arbitrary P) gap,
    fun j hj x => Or.inl (own j x hj),?_⟩
  intro j x
  obtain ⟨y,hy,he⟩ := tags j x
  exact ⟨⟨φ j,y⟩,Or.inl ⟨y,hy,rfl⟩,congrArg Prod.snd he⟩

end Strip

variable {A P : Type} {V : ℕ → Type} [Nonempty P] (L : Strip P V)
  (G : SimpleGraph (A ⊕ (Σ i, V i))) (T : Set A)

def traceColor (i : ℕ) (x : V i) : Set T := {a | G.Adj (.inl a.val) (.inr ⟨i,x⟩)}

theorem finite_attachments (N : ℕ)
    (ordered : WellQuasiOrdered (L.DecoratedMinor (traceColor G T)))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a ∉ T, ∀ z : Σ i, V i, G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨F,model,proper,fixed,rep⟩ := L.colored_prefix (traceColor G T) ordered N
  apply extend_over_touched_boundary G L.graph inner model proper
  rintro a ⟨i,x⟩ edge
  by_cases h : a ∈ T
  · obtain ⟨z,hz,he⟩ := rep i x
    have hm : (⟨a,h⟩ : T) ∈ traceColor G T i x := edge
    rw [he] at hm
    exact ⟨z,hz,hm⟩
  · exact ⟨⟨i,x⟩,fixed i (boundary a h ⟨i,x⟩ edge) x,edge⟩

/-- An arbitrary outside graph, a finite exceptional set with unrestricted attachments,
and uniformly bounded finite layers on finitely many rails. -/
theorem bounded_with_finite_attachments [Finite P] [Finite T] [(i : ℕ) → Fintype (V i)]
    (size N : ℕ) (bound : ∀ i, Fintype.card (V i) ≤ size)
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a ∉ T, ∀ z : Σ i, V i, G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  finite_attachments L G T N (bounded_labels L.bag (L.decoratedLabel (traceColor G T)) size bound)
    inner boundary

theorem labelled_with_finite_attachments [(i : ℕ) → Finite (V i)] (N : ℕ)
    (labelled : FiniteLabelledMinor (Set (P ⊕ P) × Set T))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a ∉ T, ∀ z : Σ i, V i, G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply finite_attachments L G T N _ inner boundary
  intro w
  exact labelled (fun i => V (w i)) (fun i => L.bag (w i)) (fun i => L.decoratedLabel (traceColor G T) (w i))

end LinkedStrip

namespace LinkedStrip.Examples
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open Subdivision

abbrev LadderLevel (lengths : ℕ → ℕ) (i : ℕ) := Vert Bool Unit (fun _ => lengths i)

def ladder (lengths : ℕ → ℕ) : Strip Bool (LadderLevel lengths) where
  bag i := graph ⊥ (fun _ => false) (fun _ => true) (fun _ => lengths i)
  enter _ t := .inl t
  leave _ t := .inl t
  route _ t := {.inl t}
  conn _ _ := singleton_connected _ _
  disjoint _ := fun _ _ h => Set.disjoint_singleton.mpr (fun e => h (Sum.inl.inj e))
  enter_mem _ _ := rfl
  leave_mem _ _ := rfl

/-- Every sequence of rung lengths, with arbitrarily large or aperiodic values. -/
theorem ladder_proper (lengths : ℕ → ℕ) :
    ∃ B, IsSelfMinorModel (ladder lengths).graph B ∧ IsProperModel (ladder lengths).graph B := by
  apply (ladder lengths).wqo_linked_strip
  exact marked_subdivisions_wqo (fun _ => ⊥) (fun _ _ => false) (fun _ _ => true)
    (fun _ => id) (fun _ => id) (fun i _ => lengths i) _ (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The graph on the other side of an initial segment of the ladder is arbitrary. -/
theorem attached_ladder {A : Type} (lengths : ℕ → ℕ) (N : ℕ)
    (G : SimpleGraph (A ⊕ (Σ i, LadderLevel lengths i)))
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ (ladder lengths).graph.Adj x y)
    (boundary : ∀ a (z : Σ i, LadderLevel lengths i), G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  subdivided_end (fun _ => ⊥) (fun _ _ => false) (fun _ _ => true) (fun _ => id) (fun _ => id)
    (fun i _ => lengths i) (ladder lengths) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    N G inner boundary

end LinkedStrip.Examples

#print axioms LinkedStrip.Strip.absorb
#print axioms LinkedStrip.Strip.gap_is_proper
#print axioms LinkedStrip.Strip.bounded_linked_strip
#print axioms LinkedStrip.Strip.proper_fixing_prefix
#print axioms LinkedStrip.extend_over_touched_boundary
#print axioms LinkedStrip.Strip.bounded_attached
#print axioms LinkedStrip.Strip.finite_layers_attached
#print axioms LinkedStrip.Subdivision.subdivided_end
#print axioms LinkedStrip.Strip.colored_prefix
#print axioms LinkedStrip.bounded_with_finite_attachments
#print axioms LinkedStrip.labelled_with_finite_attachments
#print axioms LinkedStrip.Examples.ladder_proper
#print axioms LinkedStrip.Examples.attached_ladder

/-! Higman comparisons of coloured subdivided paths. -/
namespace LinkedStrip.Subdivision
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open scoped List

theorem word_sublist_wqo (K : Type) [Finite K] :
    WellQuasiOrdered (fun x y : List K => x.Sublist y) := by
  have h : (Set.univ : Set K).PartiallyWellOrderedOn Eq :=
    Set.partiallyWellOrderedOn_univ_iff.mpr (Finite.wellQuasiOrdered Eq)
  have ht := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ Eq h
  intro w
  obtain ⟨i,j,lt,sub⟩ := ht (fun k => ⟨w k,by simp⟩)
  change List.SublistForall₂ Eq (w i) (w j) at sub
  obtain ⟨xs,hx,hs⟩ := List.sublistForall₂_iff.mp sub
  rw [List.forall₂_eq_eq_eq] at hx
  exact ⟨i,j,lt,by simpa only [hx] using hs⟩

theorem word_embedding {K : Type} {m n : ℕ} {f : Fin m → K} {g : Fin n → K}
    (h : (List.ofFn f).Sublist (List.ofFn g)) :
    ∃ e : Fin m ↪o Fin n, ∀ j, f j = g (e j) := by
  obtain ⟨t,ht⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  let a : Fin m ≃o Fin (List.ofFn f).length := Fin.castOrderIso (by simp)
  let b : Fin (List.ofFn g).length ≃o Fin n := Fin.castOrderIso (by simp)
  refine ⟨(a.toOrderEmbedding.trans t).trans b.toOrderEmbedding,fun j => ?_⟩
  have eq := ht (a j)
  calc
    f j = g ⟨(t (a j)).val,by simpa using (t (a j)).isLt⟩ := by
      simpa [List.get_eq_getElem,a,b] using eq
    _ = _ := congrArg g (Fin.ext rfl)

/-- Last source position already selected, using the first position before any
selection. Its fibres are intervals, and each contains its chosen embedding point. -/
noncomputable def floorIndex {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (k : Fin (n+1)) : Fin (m+1) :=
  (Finset.univ.filter (fun j => f j ≤ k)).sup id

theorem floor_mono {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) : Monotone (floorIndex f) := by
  intro a b lt
  exact Finset.sup_mono (fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans lt⟩)

theorem floor_at {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (j : Fin (m+1)) :
    floorIndex f (f j)=j := by
  apply le_antisymm
  · exact Finset.sup_le (fun k hk => f.le_iff_le.mp (Finset.mem_filter.mp hk).2)
  · exact Finset.le_sup (f:=id) (by simp)

theorem floor_zero {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) : floorIndex f 0=0 := by
  apply le_antisymm _ (Fin.zero_le _)
  rw [← floor_at f 0]
  exact floor_mono f (Fin.zero_le _)

theorem floor_last {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) :
    floorIndex f (Fin.last n)=Fin.last m := by
  apply le_antisymm (Fin.le_last _) _
  have h := floor_mono f (Fin.le_last (f (Fin.last m)))
  simpa only [floor_at] using h

theorem floor_cross {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) {a b : Fin (m+1)}
    (he : a.val+1=b.val) :
    ∃ u v : Fin (n+1), u.val+1=v.val ∧ floorIndex f u=a ∧ floorIndex f v=b := by
  have hab : a<b := by change a.val < b.val; omega
  have hlt := f.strictMono hab
  change (f a).val < (f b).val at hlt
  let u : Fin (n+1) := ⟨(f b).val-1,by have := (f b).isLt; omega⟩
  refine ⟨u,f b,by dsimp [u]; omega,?_,floor_at f b⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have ne : f j < f b := by
      change (f j).val ≤ (f b).val-1 at hj'
      change (f j).val < (f b).val
      omega
    have h := f.lt_iff_lt.mp ne
    change j.val < b.val at h
    change j.val ≤ a.val
    omega
  · have lt : f a ≤ u := by change (f a).val ≤ (f b).val-1; omega
    have hl := floor_mono f lt
    simpa only [floor_at] using hl

variable {W E K : Type} {m n : E → ℕ}
variable (emb : (e : E) → Fin (m e+1) ↪o Fin (n e+1))

noncomputable def projectVertex : Vert W E n → Vert W E m
  | .inl x => .inl x
  | .inr ⟨e,k⟩ => .inr ⟨e,floorIndex (emb e) k⟩

def interval (u : Vert W E m) : Set (Vert W E n) := {z | projectVertex emb z=u}

theorem interval_connected (G : SimpleGraph W) (start finish : E → W) (u : Vert W E m) :
    ((graph G start finish n).induce (interval emb u)).Connected := by
  cases u with
  | inl x =>
    have he : interval emb (.inl x) = {(.inl x : Vert W E n)} := by
      ext z
      rcases z with y|⟨e,k⟩ <;> simp [interval,projectVertex]
    rw [he]
    exact singleton_connected _ _
  | inr u =>
    rcases u with ⟨e,j⟩
    let S := interval (W:=W) emb (.inr ⟨e,j⟩)
    let node (k : Fin (n e+1)) (hk : floorIndex (emb e) k=j) : S :=
      ⟨.inr ⟨e,k⟩, congrArg (fun t => Sum.inr (Sigma.mk e t)) hk⟩
    have forward (a : Fin (n e+1)) (ha : floorIndex (emb e) a=j)
        (k : ℕ) (le : a.val≤k) (hi : k≤n e) (hb : floorIndex (emb e) ⟨k,by omega⟩=j) :
        ((graph G start finish n).induce S).Reachable (node a ha) (node ⟨k,by omega⟩ hb) := by
      induction k,le using Nat.le_induction with
      | base => exact Reachable.rfl
      | succ k le ih =>
        let b : Fin (n e+1) := ⟨k,by omega⟩
        let c : Fin (n e+1) := ⟨k+1,by omega⟩
        have l : a ≤ b := le
        have r : b ≤ c := by change k ≤ k+1; omega
        have low := floor_mono (emb e) l
        have high := floor_mono (emb e) r
        have hh : floorIndex (emb e) b=j := le_antisymm (high.trans hb.le) (ha ▸ low)
        exact (ih (by omega) hh).trans (Adj.reachable (PathAdj.next e b c rfl))
    have repr (z : S) : ∃ (k : Fin (n e+1)) (hk : floorIndex (emb e) k=j), z=node k hk := by
      rcases z with ⟨x|⟨f,k⟩,hz⟩
      · cases (show Sum.inl x = (Sum.inr ⟨e,j⟩ : Vert W E m) from hz)
      · have eq := Sum.inr.inj (show (Sum.inr ⟨f,floorIndex (emb f) k⟩ : Vert W E m) =
            .inr ⟨e,j⟩ from hz)
        obtain rfl : f=e := congrArg Sigma.fst eq
        exact ⟨k,(Sigma.mk.inj eq).2.eq,rfl⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_,⟨node (emb e j) (floor_at _ _)⟩⟩
    intro z w
    obtain ⟨a,ha,rfl⟩ := repr z
    obtain ⟨b,hb,rfl⟩ := repr w
    rcases le_total a b with h|h
    · exact forward a ha b.val h (Nat.le_of_lt_succ b.isLt) hb
    · exact (forward b hb a.val h (Nat.le_of_lt_succ a.isLt) ha).symm

theorem interval_edges (G : SimpleGraph W) (start finish : E → W) {u v : Vert W E m}
    (h : (graph G start finish m).Adj u v) :
    ∃ a ∈ interval emb u, ∃ b ∈ interval emb v, (graph G start finish n).Adj a b := by
  have mem (e : E) {a : Fin (n e+1)} {j : Fin (m e+1)} (eq : floorIndex (emb e) a=j) :
      (.inr ⟨e,a⟩ : Vert W E n) ∈ interval emb (.inr ⟨e,j⟩) :=
    congrArg (fun t => Sum.inr (Sigma.mk e t)) eq
  cases h with
  | core edge => exact ⟨_,rfl,_,rfl,.core edge⟩
  | enter e => exact ⟨_,rfl,_,mem e (floor_zero _),.enter e⟩
  | enterRev e => exact ⟨_,mem e (floor_zero _),_,rfl,.enterRev e⟩
  | exit e => exact ⟨_,mem e (floor_last _),_,rfl,.exit e⟩
  | exitRev e => exact ⟨_,rfl,_,mem e (floor_last _),.exitRev e⟩
  | next e x y h =>
    obtain ⟨a,b,step,ha,hb⟩ := floor_cross (emb e) h
    exact ⟨_,mem e ha,_,mem e hb,.next e a b step⟩
  | prev e x y h =>
    obtain ⟨a,b,step,ha,hb⟩ := floor_cross (emb e) h
    exact ⟨_,mem e hb,_,mem e ha,.prev e a b step⟩

theorem label_path_model (G : SimpleGraph W) (start finish : E → W)
    (f : Vert W E m → K) (g : Vert W E n → K) (core_labels : ∀ x, f (.inl x)=g (.inl x))
    (labels : ∀ e j, f (.inr ⟨e,j⟩)=g (.inr ⟨e,emb e j⟩)) :
    LabelModel (graph G start finish m) (graph G start finish n) f g := by
  refine ⟨interval emb,interval_connected emb G start finish,?_,
    fun _ _ h => interval_edges emb G start finish h,?_⟩
  · intro x y ne
    exact Set.disjoint_left.mpr (fun z (hx : projectVertex emb z=x) (hy : projectVertex emb z=y) =>
      ne (hx.symm.trans hy))
  · rintro (x|⟨e,j⟩)
    · exact ⟨.inl x,rfl,core_labels x⟩
    · exact ⟨.inr ⟨e,emb e j⟩,congrArg (fun t => Sum.inr (Sigma.mk e t)) (floor_at _ _),labels e j⟩

end LinkedStrip.Subdivision
#print axioms LinkedStrip.Subdivision.word_sublist_wqo
#print axioms LinkedStrip.Subdivision.label_path_model
namespace LinkedStrip.Subdivision
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Arbitrary finite labels, including labels on the interior of every subdivided path.
Higman's lemma compares the label words on the finitely many paths simultaneously.
The fibres from `label_path_model` recover the original edges at adjacent interval boundaries. -/
theorem labelled_subdivisions_wqo {W E K : Type} [Finite W] [Finite E] [Finite K]
    (shapes : ℕ → SimpleGraph W) (starts ends : ℕ → E → W) (lengths : ℕ → E → ℕ)
    (lab : (i : ℕ) → Vert W E (lengths i) → K) :
    WellQuasiOrdered (fun i j => LabelModel (graph (shapes i) (starts i) (ends i) (lengths i))
      (graph (shapes j) (starts j) (ends j) (lengths j)) (lab i) (lab j)) := by
  classical
  let D := SimpleGraph W × (E → W) × (E → W) × (W → K)
  let data (i : ℕ) : D := ⟨shapes i,starts i,ends i,fun x => lab i (.inl x)⟩
  let words (i : ℕ) (e : E) := List.ofFn (fun j : Fin (lengths i e+1) => lab i (.inr ⟨e,j⟩))
  let : IsPreorder (List K) (fun x y => x.Sublist y) :=
    { refl := List.Sublist.refl, trans := fun _ _ _ ab bc => ab.trans bc }
  have hwords : WellQuasiOrdered (fun a b : E → List K => ∀ e, (a e).Sublist (b e)) :=
    WellQuasiOrdered.pi (fun _ => word_sublist_wqo K)
  have hboth := (Finite.wellQuasiOrdered (α:=D) Eq).prod hwords
  intro w
  obtain ⟨a,b,lt,eq,sub⟩ := hboth (fun k => (data (w k),words (w k)))
  let i := w a
  let j := w b
  have hg : shapes i=shapes j := congrArg (fun d : D => d.1) eq
  have hs : starts i=starts j := congrArg (fun d : D => d.2.1) eq
  have ht : ends i=ends j := congrArg (fun d : D => d.2.2.1) eq
  have hc (x : W) : lab i (.inl x)=lab j (.inl x) :=
    congrFun (congrArg (fun d : D => d.2.2.2) eq) x
  have hp (e : E) : ∃ f : Fin (lengths i e+1) ↪o Fin (lengths j e+1),
      ∀ k, lab i (.inr ⟨e,k⟩)=lab j (.inr ⟨e,f k⟩) := word_embedding (sub e)
  choose emb sameLabels using hp
  refine ⟨a,b,lt,?_⟩
  change LabelModel (graph (shapes i) (starts i) (ends i) (lengths i))
    (graph (shapes j) (starts j) (ends j) (lengths j)) (lab i) (lab j)
  rw [hg,hs,ht]
  exact label_path_model emb _ _ _ _ _ hc sameLabels

/-- Both rail ports can be anywhere in a layer. Each exceptional exterior vertex
may independently touch arbitrary vertices of arbitrarily long subdivided paths. -/
theorem higman_subdivided_attachments {W E P A : Type} [Finite W] [Finite E] [Finite P] [Nonempty P]
    (shapes : ℕ → SimpleGraph W) (starts ends : ℕ → E → W) (lengths : ℕ → E → ℕ)
    (L : Strip P (fun i => Vert W E (lengths i)))
    (bags : ∀ i, L.bag i = graph (shapes i) (starts i) (ends i) (lengths i))
    (N : ℕ) (G : SimpleGraph (A ⊕ (Σ i, Vert W E (lengths i)))) (T : Set A) [Finite T]
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ L.graph.Adj x y)
    (boundary : ∀ a ∉ T, ∀ z : Σ i, Vert W E (lengths i), G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  apply finite_attachments L G T N _ inner boundary
  intro w
  obtain ⟨a,b,lt,h⟩ := labelled_subdivisions_wqo shapes starts ends lengths
    (L.decoratedLabel (traceColor G T)) w
  refine ⟨a,b,lt,?_⟩
  change LabelModel (L.bag (w a)) (L.bag (w b)) _ _
  simpa only [bags] using h

end LinkedStrip.Subdivision

namespace LinkedStrip.Examples
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Finitely many arbitrary neighbourhoods anywhere on the rungs are permitted. -/
theorem ladder_with_finite_attachments {A : Type} (lengths : ℕ → ℕ) (N : ℕ)
    (G : SimpleGraph (A ⊕ (Σ i, LadderLevel lengths i))) (T : Set A) [Finite T]
    (inner : ∀ x y, G.Adj (.inr x) (.inr y) ↔ (ladder lengths).graph.Adj x y)
    (boundary : ∀ a ∉ T, ∀ z : Σ i, LadderLevel lengths i, G.Adj (.inl a) (.inr z) → z.1 ≤ N) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B :=
  Subdivision.higman_subdivided_attachments (fun _ => ⊥) (fun _ _ => false) (fun _ _ => true)
    (fun i _ => lengths i) (ladder lengths) (fun _ => rfl) N G T inner boundary

end LinkedStrip.Examples
#print axioms LinkedStrip.Subdivision.labelled_subdivisions_wqo
#print axioms LinkedStrip.Subdivision.higman_subdivided_attachments
#print axioms LinkedStrip.Examples.ladder_with_finite_attachments
