import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3
import Mathlib

/-!
# Completing a digraph up to the short-cycle threshold

Consider a counterexample with a missing unordered pair. Add arcs while
keeping a missing pair and avoiding every directed cycle of length at
most the prescribed bound. A finite maximum exists.

A positive-minimum-outdegree digraph with exactly one missing unordered
pair already contains a digon or a triangle. To see this, minimize the
outdegree. Along an arc from a vertex comparable with every other vertex
the outdegree must strictly drop if there is no digon or triangle.
Along an arc from an endpoint of the missing pair the outdegree cannot
increase. Its target is comparable with every other vertex, giving the
same contradiction after one more step.

Consequently, when the cycle bound is at least three a maximal
counterexample has a second missing pair available. Adding either arc of
any nonedge then creates a short simple cycle. Cutting at that arc gives
a short return path in the original digraph. At bound three, each
nonedge is the diagonal of an induced directed four-cycle. These
properties restrict the two remaining conjectural cases.

The bound in the triangle case is sharp even with the induced-square
condition. We check the cyclic example of Behzad, Chartrand and Wall
(https://doi.org/10.4064/fm-69-3-227-231) on 3r+1 vertices.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R2
open Finset OMA.S_opg_caccetta_haggkvist_conjecture

theorem one_missing_pair {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (hl : ∀ x, ¬G.Adj x x) (pos : ∀ u, 0<outdegree G u)
    (two : ∀ u v, G.Adj u v → ¬G.Adj v u)
    (three : ∀ u v w, G.Adj u v → G.Adj v w → ¬G.Adj w u)
    {a b : V} (neab : a≠b) (ab : ¬G.Adj a b) (ba : ¬G.Adj b a)
    (only : ∀ u v, u ≠ v → ¬G.Adj u v → ¬G.Adj v u →
      (u=a ∧ v=b) ∨ (u=b ∧ v=a)) : False := by
  classical
  let N (u : V) := univ.filter (G.Adj u)
  have next (u) : ∃ v, G.Adj u v := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (pos u)
    exact ⟨v,(mem_filter.mp hv).2⟩
  have row {u v : V} (uv : G.Adj u v) (T : Finset V)
      (cover : ∀ w, u≠w → ¬G.Adj u w → ¬G.Adj w u → w∈T) :
      (N v).card+1 ≤ (N u).card+T.card := by
    have sub : insert v (N v) ⊆ N u ∪ T := by
      intro w hw
      rcases mem_insert.mp hw with he | hv
      · subst w
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,uv⟩)
      · have vw := (mem_filter.mp hv).2
        by_cases uw : G.Adj u w
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,uw⟩)
        · have une : u≠w := by rintro rfl; exact two u v uv vw
          exact mem_union_right _ (cover w une uw (three u v w uv vw))
    have card := (card_le_card sub).trans (card_union_le _ _)
    rwa [card_insert_of_notMem (by simp [N,hl])] at card
  have ordinary {u : V} (mini : ∀ v, (N u).card ≤ (N v).card) (ua : u≠a) (ub : u≠b) : False := by
    obtain ⟨v,uv⟩ := next u
    have bd := row uv ∅ (by
      intro w ne fwd rev
      rcases only u w ne fwd rev with h | h
      · exact (ua h.1).elim
      · exact (ub h.1).elim)
    have hv := mini v
    simp only [card_empty,add_zero] at bd
    omega
  obtain ⟨z,_,hz⟩ := exists_min_image (univ : Finset V) (fun u => (N u).card) univ_nonempty
  have mini (v : V) := hz v (mem_univ v)
  have za : z=a ∨ z=b := by
    by_contra! h
    exact ordinary mini h.1 h.2
  obtain ⟨w,zw⟩ := next z
  have wa : w≠a := by
    intro h
    rcases za with he | he
    · exact hl a (by simpa only [he,h] using zw)
    · exact ba (by simpa only [he,h] using zw)
  have wb : w≠b := by
    intro h
    rcases za with he | he
    · exact ab (by simpa only [he,h] using zw)
    · exact hl b (by simpa only [he,h] using zw)
  let partner := if z=a then b else a
  have bd := row zw {partner} (by
    intro v ne fwd rev
    rcases only z v ne fwd rev with h | h
    · simp [partner,h.1,h.2]
    · simp [partner,h.1,h.2,Ne.symm neab])
  have le : (N w).card ≤ (N z).card := by simpa using bd
  exact ordinary (fun v => le.trans (mini v)) wa wb

open scoped Fin.NatCast in
theorem path_from_inserted_cycle {V : Type} (G : Digraph V) {u v : V} {k : ℕ}
    (hk : 2 ≤ k) (c : Fin k → V) (hc : Function.Injective c)
    (step : ∀ i, G.Adj (c i) (c (finRotate k i)) ∨ (c i=u ∧ c (finRotate k i)=v))
    (free : ¬HasDirectedCycleOfLength G k) :
    ∃ f : ℕ → V, f 0=v ∧ f (k-1)=u ∧ ∀ t<k-1, G.Adj (f t) (f (t+1)) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  have uses : ∃ i : Fin k, c i=u ∧ c (finRotate k i)=v := by
    by_contra h
    apply free
    refine ⟨hk,c,hc,fun i => ?_⟩
    exact (step i).resolve_right (fun e => h ⟨i,e⟩)
  obtain ⟨i,hu,hv⟩ := uses
  let f (t : ℕ) := c (i+((t+1 : ℕ) : Fin k))
  refine ⟨f,?_,?_,?_⟩
  · simpa [f,finRotate_apply] using hv
  · change c (i+((k-1+1 : ℕ) : Fin k))=u
    rw [show k-1+1=k by omega,Fin.natCast_self,add_zero]
    exact hu
  · intro t ht
    let j := i+((t+1 : ℕ) : Fin k)
    have jne : j ≠ i := by
      intro eq
      have z : ((t+1 : ℕ) : Fin k)=0 := by
        apply add_left_cancel (a:=i)
        simpa [j] using eq
      have dz := Fin.natCast_eq_zero.mp z
      have l := Nat.le_of_dvd (show 0<t+1 by omega) dz
      omega
    have adj := (step j).resolve_right (fun e => jne (hc (e.1.trans hu.symm)))
    simpa [f,j,finRotate_apply,Nat.cast_add,add_assoc] using adj

theorem maximal_extension {V : Type} [Fintype V] (G : Digraph V) (K : ℕ)
    (hl : ∀ x, ¬G.Adj x x)
    (miss : ∃ a b, a≠b ∧ ¬G.Adj a b ∧ ¬G.Adj b a)
    (free : ∀ k≤K, ¬HasDirectedCycleOfLength G k) :
    ∃ D : Digraph V, (∀ u v, G.Adj u v → D.Adj u v) ∧
      (∀ x, ¬D.Adj x x) ∧ (∃ a b, a≠b ∧ ¬D.Adj a b ∧ ¬D.Adj b a) ∧
      (∀ k≤K, ¬HasDirectedCycleOfLength D k) ∧
      (∀ u v, u≠v → ¬D.Adj u v →
        (∃ a b, a≠b ∧ ¬D.Adj a b ∧ ¬D.Adj b a ∧
          ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))) →
        ∃ d, 0<d ∧ d<K ∧ ∃ f : ℕ → V, f 0=v ∧ f d=u ∧
          ∀ t<d, D.Adj (f t) (f (t+1))) := by
  classical
  let graph (E : Finset (V×V)) : Digraph V := ⟨fun u v => (u,v) ∈ E⟩
  let base := univ.filter (fun z : V×V => G.Adj z.1 z.2)
  let good (E : Finset (V×V)) : Prop :=
    base ⊆ E ∧ (∀ x, (x,x) ∉ E) ∧
    (∃ a b, a≠b ∧ (a,b) ∉ E ∧ (b,a) ∉ E) ∧
    (∀ k≤K, ¬HasDirectedCycleOfLength (graph E) k)
  have eq : graph base=G := by ext u v; simp [graph,base]
  have init : good base := by
    refine ⟨Subset.rfl,?_,?_,?_⟩
    · simpa [base] using hl
    · simpa [base] using miss
    · simpa only [eq] using free
  obtain ⟨E,hE,hmax⟩ := exists_max_image (univ.filter good) Finset.card
    ⟨base,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  obtain ⟨sup,loops,gap,frees⟩ := (mem_filter.mp hE).2
  refine ⟨graph E,?_,loops,gap,frees,?_⟩
  · intro u v uv
    exact sup (mem_filter.mpr ⟨mem_univ _,uv⟩)
  intro u v uv noarc rest
  obtain ⟨a,b,ne,ab,ba,diff⟩ := rest
  let E' := insert (u,v) E
  have nd : (u,v) ∉ E := noarc
  have stop : ¬good E' := by
    intro b
    have l := hmax E' (mem_filter.mpr ⟨mem_univ _,b⟩)
    simp [E',nd] at l
  have cyc : ∃ k≤K, HasDirectedCycleOfLength (graph E') k := by
    by_contra! empty
    apply stop
    refine ⟨sup.trans (subset_insert _ _),?_,⟨a,b,ne,?_,?_⟩,empty⟩
    · intro t h
      rcases mem_insert.mp h with he | he
      · exact uv ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
      · exact loops t he
    · intro h
      rcases mem_insert.mp h with he | he
      · exact diff (Or.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
      · exact ab he
    · intro h
      rcases mem_insert.mp h with he | he
      · exact diff (Or.inr ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩)
      · exact ba he
  obtain ⟨k,le,hk,c,inj,step⟩ := cyc
  have edge (i : Fin k) : (graph E).Adj (c i) (c (finRotate k i)) ∨
      (c i=u ∧ c (finRotate k i)=v) := by
    rcases mem_insert.mp (step i) with he | he
    · exact Or.inr ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    · exact Or.inl he
  obtain ⟨f,hf,hg,steps⟩ := path_from_inserted_cycle (graph E) hk c inj edge (frees k le)
  exact ⟨k-1,by omega,by omega,f,hf,hg,steps⟩

theorem directed_digon {V : Type} (G : Digraph V) (hl : ∀ x, ¬G.Adj x x)
    {a b : V} (ab : G.Adj a b) (ba : G.Adj b a) : HasDirectedCycleOfLength G 2 := by
  have ne : a ≠ b := by rintro rfl; exact hl _ ab
  have r0 : finRotate 2 (0 : Fin 2)=1 := by decide
  have r1 : finRotate 2 (1 : Fin 2)=0 := by decide
  refine ⟨by decide,![a,b],?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp_all

theorem directed_triangle {V : Type} (G : Digraph V) (hl : ∀ x, ¬G.Adj x x)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    HasDirectedCycleOfLength G 3 := by
  have nab : a ≠ b := by rintro rfl; exact hl _ ab
  have nbc : b ≠ c := by rintro rfl; exact hl _ bc
  have nca : c ≠ a := by rintro rfl; exact hl _ ca
  have r0 : finRotate 3 (0 : Fin 3)=1 := by decide
  have r1 : finRotate 3 (1 : Fin 3)=2 := by decide
  have r2 : finRotate 3 (2 : Fin 3)=0 := by decide
  refine ⟨by decide,![a,b,c],?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp_all

theorem return_in_two {V : Type} (G : Digraph V) {u v : V} (uv : ¬G.Adj u v)
    (path : ∃ d, 0<d ∧ d<3 ∧ ∃ f : ℕ → V, f 0=u ∧ f d=v ∧
      ∀ t<d, G.Adj (f t) (f (t+1))) : ∃ w, G.Adj u w ∧ G.Adj w v := by
  obtain ⟨d,lo,hi,f,hu,hv,edge⟩ := path
  have hd : d=2 := by
    by_contra h
    have e : d=1 := by omega
    subst d
    exact uv (by simpa [hu,hv] using edge 0 (by decide))
  subst d
  exact ⟨f 1,by simpa [hu] using edge 0 (by decide),by simpa [hv] using edge 1 (by decide)⟩

theorem square_at_missing_pair {V : Type} (G : Digraph V) (hl : ∀ x, ¬G.Adj x x)
    (free : ∀ k≤3, ¬HasDirectedCycleOfLength G k) {u v : V}
    (forward : ∃ x, G.Adj u x ∧ G.Adj x v) (back : ∃ y, G.Adj v y ∧ G.Adj y u) :
    ∃ x y, x≠y ∧ G.Adj u x ∧ G.Adj x v ∧ G.Adj v y ∧ G.Adj y u ∧
      ¬G.Adj x y ∧ ¬G.Adj y x := by
  obtain ⟨x,ux,xv⟩ := forward
  obtain ⟨y,vy,yu⟩ := back
  refine ⟨x,y,?_,ux,xv,vy,yu,?_,?_⟩
  · rintro rfl
    exact free 2 (by decide) (directed_digon G hl ux yu)
  · intro xy
    exact free 3 (by decide) (directed_triangle G hl ux xy yu)
  · intro yx
    exact free 3 (by decide) (directed_triangle G hl xv vy yx)

/-- The arc count is adapted from the merged dense-range proof by @cee4rd. -/
theorem dense_case {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 1≤r) (hloop : ∀ v, ¬G.Adj v v) (hdeg : ∀ v, r ≤ outdegree G v)
    (hn : Fintype.card V ≤ 2*r) :
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdig : ∃ u v, u ≠ v ∧ G.Adj u v ∧ G.Adj v u := by
    by_contra hno
    push Not at hno
    have hin : ∀ w, (Finset.univ.filter (fun v => G.Adj v w)).card + r + 1 ≤ Fintype.card V := by
      intro w
      have hdisj : Disjoint (Finset.univ.filter (fun v => G.Adj v w))
          (Finset.univ.filter (fun v => G.Adj w v)) := by
        rw [Finset.disjoint_filter]
        intro v _ h1 h2
        have hne : v ≠ w := by
          rintro rfl
          exact hloop v h1
        exact hno v w hne h1 h2
      have hw : w ∉ (Finset.univ.filter (fun v => G.Adj v w)) ∪
          (Finset.univ.filter (fun v => G.Adj w v)) := by
        simp [hloop w]
      have hcard := Finset.card_le_univ (insert w ((Finset.univ.filter (fun v => G.Adj v w)) ∪
          (Finset.univ.filter (fun v => G.Adj w v))))
      rw [Finset.card_insert_of_notMem hw, Finset.card_union_of_disjoint hdisj] at hcard
      have hd := hdeg w
      unfold outdegree at hd
      omega
    have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V)) (r := G.Adj)
    have h1 : Fintype.card V * r ≤
        ∑ a : V, ((Finset.univ : Finset V).bipartiteAbove G.Adj a).card := by
      rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have hd := hdeg a
      unfold outdegree at hd
      simpa [Finset.bipartiteAbove] using hd
    have h2 : ∑ b : V, ((Finset.univ : Finset V).bipartiteBelow G.Adj b).card ≤
        Fintype.card V * (r - 1) := by
      rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun b _ => ?_)
      have hb := hin b
      have hb' : ((Finset.univ : Finset V).bipartiteBelow G.Adj b).card =
          (Finset.univ.filter (fun v => G.Adj v b)).card := by
        simp [Finset.bipartiteBelow]
      rw [hb']
      omega
    have h3 : Fintype.card V * (r - 1) < Fintype.card V * r :=
      (Nat.mul_lt_mul_left hpos).mpr (by omega)
    omega
  obtain ⟨u, v, hne, huv, hvu⟩ := hdig
  have hlt : r < Fintype.card V := by
    have hsub : (Finset.univ.filter (fun w => G.Adj u w)) ⊆ Finset.univ.erase u := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ w⟩
      rintro rfl
      exact hloop _ hw.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
    have hd := hdeg u
    unfold outdegree at hd
    omega
  refine ⟨2,?_,directed_digon G hloop huv hvu⟩
  refine Nat.succ_le_of_lt (Nat.lt_ceil.mpr ?_)
  have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  rw [Nat.cast_one,lt_div_iff₀ hrq,one_mul]
  exact_mod_cast hlt

open scoped Classical Fin.NatCast in
/-- The cyclic graph of order three times its degree plus one already meets the square condition. -/
theorem sharp_triangle_order (r : ℕ) (hr : 0 < r) :
    let D : Digraph (Fin (3*r+1)) := ⟨fun u v => 0 < (v-u).val ∧ (v-u).val ≤ r⟩
    (∀ u, outdegree D u = r) ∧ (∀ k≤3, ¬HasDirectedCycleOfLength D k) ∧
    (∀ u, ¬D.Adj u u) ∧ (∃ a b, a≠b ∧ ¬D.Adj a b ∧ ¬D.Adj b a) ∧
    (∀ u v, u≠v → ¬D.Adj u v → ¬D.Adj v u →
      ∃ x y, x≠y ∧ D.Adj u x ∧ D.Adj x v ∧ D.Adj v y ∧ D.Adj y u ∧
        ¬D.Adj x y ∧ ¬D.Adj y x) := by
  classical
  let N := 3*r+1
  let D : Digraph (Fin N) := ⟨fun u v => 0 < (v-u).val ∧ (v-u).val ≤ r⟩
  change (∀ u, outdegree D u=r) ∧ _ ∧ _
  have lift (x : Fin N) : ((x.val : ℕ) : Fin N)=x := by apply Fin.ext; simp
  have addcast (a b : ℕ) : ((a+b : ℕ) : Fin N)=(a : Fin N)+(b : Fin N) := by
    apply Fin.ext
    change (a+b)%N=(a%N+b%N)%N
    exact Nat.add_mod a b N
  have step (u : Fin N) (d : ℕ) (lo : 0<d) (hi : d≤r) : D.Adj u (u+(d : Fin N)) := by
    have lt : d<N := by dsimp [N]; omega
    simpa [D,Fin.val_natCast,Nat.mod_eq_of_lt lt] using And.intro lo hi
  have impossible (d : ℕ) (lo : 0<d) (hi : d<N) : (d : Fin N) ≠ 0 := by
    intro z
    exact (Nat.not_dvd_of_pos_of_lt lo hi) (Fin.natCast_eq_zero.mp z)
  constructor
  · intro u
    let e : Fin r ↪ Fin N := ⟨fun i => u+((i.val+1 : ℕ) : Fin N),by
      intro i j h
      have eq := congrArg Fin.val (add_left_cancel h)
      have li : i.val+1<N := by dsimp [N]; omega
      have lj : j.val+1<N := by dsimp [N]; omega
      apply Fin.ext
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt li,Nat.mod_eq_of_lt lj] at eq
      omega⟩
    have same : univ.filter (D.Adj u) = univ.map e := by
      ext v
      constructor
      · intro hv
        obtain ⟨lo,hi⟩ := (mem_filter.mp hv).2
        let d := (v-u).val
        have hd : d-1+1=d := by dsimp [d]; omega
        refine mem_map.mpr ⟨⟨d-1,by dsimp [d]; omega⟩,mem_univ _,?_⟩
        change u+((d-1+1 : ℕ) : Fin N)=v
        rw [hd,show (d : Fin N)=v-u from lift _]
        abel
      · rintro hv
        obtain ⟨i,_,rfl⟩ := mem_map.mp hv
        exact mem_filter.mpr ⟨mem_univ _,step u _ (by omega) (by omega)⟩
    simp [outdegree,same]
  constructor
  · intro k hk hcycle
    obtain ⟨kt,c,_,arc⟩ := hcycle
    let w (i : Fin k) := (c (finRotate k i)-c i).val
    have hw (i : Fin k) : 0 < w i ∧ w i ≤ r := arc i
    let T := ∑ i, w i
    have Tpos : 0 < T := by
      have _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
      exact sum_pos (fun i _ => (hw i).1) univ_nonempty
    have Tmax : T ≤ k*r := by
      calc T ≤ ∑ _ : Fin k, r := sum_le_sum (fun i _ => (hw i).2)
           _ = k*r := by simp
    have Ts : T<N := by
      have bd := Nat.mul_le_mul_right r hk
      dsimp [N]
      omega
    apply impossible T Tpos Ts
    change (↑(∑ i, w i) : Fin N)=0
    have sumcast (S : Finset (Fin k)) :
        ((∑ i ∈ S, w i : ℕ) : Fin N) = ∑ i ∈ S, (w i : Fin N) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S new ih => rw [sum_insert new,sum_insert new,addcast,ih]
    rw [sumcast]
    simp only [w,lift,sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (finRotate k) c
  · refine ⟨?_,?_,?_⟩
    · intro u
      simp
    · let z : Fin N := ((r+1 : ℕ) : Fin N)
      have zr : r+1<N := by dsimp [N]; omega
      have zval : z.val=r+1 := by simp [z,Fin.val_natCast,Nat.mod_eq_of_lt zr]
      have nz : z≠0 := by
        intro eq
        rw [eq] at zval
        simp at zval
      have e : (0 : Fin N)-z=((2*r : ℕ) : Fin N) := by
        apply sub_eq_iff_eq_add.mpr
        dsimp only [z]
        rw [←addcast,show 2*r+(r+1)=N by dsimp [N]; omega,Fin.natCast_self]
      have back : ((0 : Fin N)-z).val=2*r := by
        rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by dsimp [N]; omega)]
      refine ⟨0,z,Ne.symm nz,?_,?_⟩
      · change ¬(0<(z-0).val ∧ (z-0).val≤r)
        simp [zval]
      · change ¬(0<(0-z).val ∧ (0-z).val≤r)
        rw [back]
        omega
    · intro u v ne uv vu
      let d := (v-u).val
      let e := (u-v).val
      have fd : (d : Fin N)=v-u := lift _
      have fe : (e : Fin N)=u-v := lift _
      have dlo : 0<d := by
        by_contra! h
        have z : d=0 := by omega
        rw [z,Nat.cast_zero] at fd
        exact ne (sub_eq_zero.mp fd.symm).symm
      have elo : 0<e := by
        by_contra! h
        have z : e=0 := by omega
        rw [z,Nat.cast_zero] at fe
        exact ne (sub_eq_zero.mp fe.symm)
      have dl : r<d := lt_of_not_ge (fun le => uv ⟨dlo,le⟩)
      have el : r<e := lt_of_not_ge (fun le => vu ⟨elo,le⟩)
      have z : ((d+e : ℕ) : Fin N)=0 := by rw [Nat.cast_add,fd,fe]; abel
      have divides := Fin.natCast_eq_zero.mp z
      have dn : d<N := (v-u).isLt
      have en : e<N := (u-v).isLt
      have le := Nat.le_of_dvd (show 0<d+e by omega) divides
      have modzero := Nat.mod_eq_zero_of_dvd divides
      rw [Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega)] at modzero
      have total : d+e=3*r+1 := by dsimp [N] at *; omega
      have walk (a b : Fin N) (j : ℕ) (cast : (j : Fin N)=b-a) (lo : r<j) (hi : j≤2*r) :
          D.Adj (a+(r : Fin N)) b := by
        have last : a+(r : Fin N)+((j-r : ℕ) : Fin N)=b := by
          rw [add_assoc,←Nat.cast_add,show r+(j-r)=j by omega,cast]
          abel
        exact last ▸ step (a+(r : Fin N)) _ (by omega) (by omega)
      refine ⟨u+(r : Fin N),v+(r : Fin N),fun eq => ne (add_right_cancel eq),
        step u _ hr le_rfl,walk u v d fd dl (by omega),step v _ hr le_rfl,
        walk v u e fe el (by omega),?_,?_⟩
      · simpa [D,add_sub_add_right_eq_sub] using uv
      · simpa [D,add_sub_add_right_eq_sub] using vu

/-- Triangle range with a directed induced square across every nonedge. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] (r : ℕ),
    1 ≤ r → Fintype.card V ≤ 3*r → (∀ v, ¬D.Adj v v) → (∀ v, r ≤ outdegree D v) →
    (∃ a b, a≠b ∧ ¬D.Adj a b ∧ ¬D.Adj b a) →
    (∀ u v, u≠v → ¬D.Adj u v → ¬D.Adj v u →
      ∃ x y, x≠y ∧ D.Adj u x ∧ D.Adj x v ∧ D.Adj v y ∧ D.Adj y u ∧
        ¬D.Adj x y ∧ ¬D.Adj y x) →
    ∃ k, k≤3 ∧ HasDirectedCycleOfLength D k

/-- Larger cycle bounds on digraphs with short paths in both directions between nonneighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] (r K : ℕ),
    1 ≤ r → 4 ≤ K → Fintype.card V ≤ K*r → (∀ v, ¬D.Adj v v) →
    (∀ v, r ≤ outdegree D v) → (∃ a b, a≠b ∧ ¬D.Adj a b ∧ ¬D.Adj b a) →
    (∀ u v, u≠v → ¬D.Adj u v → ¬D.Adj v u →
      ∃ d, 0<d ∧ d<K ∧ ∃ f : ℕ → V, f 0=u ∧ f d=v ∧
        ∀ t<d, D.Adj (f t) (f (t+1))) →
    ∃ k, k≤K ∧ HasDirectedCycleOfLength D k

/-- The original bound also implies each restricted case. -/
theorem restricted_cases (all : OMA.R_opg_caccetta_haggkvist_conjecture_R3.H2) : H1 ∧ H2 := by
  have transfer (V : Type) [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
      (r K : ℕ) (hr : 1≤r) (size : Fintype.card V≤K*r) (hl : ∀ x, ¬D.Adj x x)
      (deg : ∀ x, r≤outdegree D x) (missing : ∃ a b, a≠b ∧ ¬D.Adj a b ∧ ¬D.Adj b a) :
      ∃ k, k≤K ∧ HasDirectedCycleOfLength D k := by
    obtain ⟨a,b,ne,ab,ba⟩ := missing
    obtain ⟨k,hk,cycle⟩ := all V D r hr hl deg
      (fun sem => (sem a b ne).elim ab ba)
    have hrq : 0 < (r : ℚ) := by exact_mod_cast hr
    have bound : ⌈(Fintype.card V : ℚ)/r⌉₊ ≤ K := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ hrq).mpr
      exact_mod_cast size
    exact ⟨k,hk.trans bound,cycle⟩
  constructor
  · intro V _ _ D _ r hr size hl deg gap _
    exact transfer V D r 3 hr size hl deg gap
  · intro V _ _ D _ r K hr _ size hl deg gap _
    exact transfer V D r K hr size hl deg gap

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3.H2 := by
  intro htri hlong V _ _ G _ r hr loops deg nonsemi
  classical
  let K := ⌈(Fintype.card V : ℚ)/r⌉₊
  have size : Fintype.card V ≤ K*r := by
    have h : (Fintype.card V : ℚ)/r ≤ (K : ℚ) := Nat.le_ceil _
    have hrq : 0 < (r : ℚ) := by exact_mod_cast hr
    exact_mod_cast (div_le_iff₀ hrq).mp h
  by_contra! free
  have threele : 3 ≤ K := by
    by_contra! small
    have order := size.trans (Nat.mul_le_mul_right r (show K≤2 by omega))
    obtain ⟨k,hk,hg⟩ := dense_case G r hr loops deg order
    exact free k hk hg
  have missing : ∃ a b, a≠b ∧ ¬G.Adj a b ∧ ¬G.Adj b a := by
    push Not at nonsemi
    exact nonsemi
  obtain ⟨D,contains,dloop,gap,dfree,maximal⟩ := maximal_extension G K loops missing free
  have ddeg (v : V) : r ≤ outdegree D v := by
    apply (deg v).trans
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,contains _ _ (Finset.mem_filter.mp hw).2⟩
  have no2 (u v) (uv : D.Adj u v) (vu : D.Adj v u) : False :=
    dfree 2 (by omega) (directed_digon D dloop uv vu)
  have no3 (u v w) (uv : D.Adj u v) (vw : D.Adj v w) (wu : D.Adj w u) : False :=
    dfree 3 threele (directed_triangle D dloop uv vw wu)
  have paths (u v) (ne : u≠v) (uv : ¬D.Adj u v) (vu : ¬D.Adj v u) :
      ∃ d, 0<d ∧ d<K ∧ ∃ f : ℕ → V, f 0=u ∧ f d=v ∧
        ∀ t<d, D.Adj (f t) (f (t+1)) := by
    apply maximal v u ne.symm vu
    by_contra lone
    apply one_missing_pair D dloop (fun w => hr.trans (ddeg w)) no2 no3 ne.symm vu uv
    intro a b ab nf nb
    by_contra different
    exact lone ⟨a,b,ab,nf,nb,different⟩
  by_cases eq : K=3
  · have sq (u v) (ne : u≠v) (uv : ¬D.Adj u v) (vu : ¬D.Adj v u) :
        ∃ x y, x≠y ∧ D.Adj u x ∧ D.Adj x v ∧ D.Adj v y ∧ D.Adj y u ∧
          ¬D.Adj x y ∧ ¬D.Adj y x := by
      apply square_at_missing_pair D dloop (fun k hk => dfree k (by omega))
      · apply return_in_two D uv
        simpa only [eq] using paths u v ne uv vu
      · apply return_in_two D vu
        simpa only [eq] using paths v u ne.symm vu uv
    obtain ⟨k,hk,cyc⟩ := htri V D r hr (by simpa only [eq] using size) dloop ddeg gap sq
    exact dfree k (by omega) cyc
  · obtain ⟨k,hk,cyc⟩ := hlong V D r K hr (by omega) size dloop ddeg gap paths
    exact dfree k hk cyc

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R2
