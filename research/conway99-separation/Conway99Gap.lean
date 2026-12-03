import Conway99Extremizers

/-! # The gap above the minimum distance between Conway graphs

Distinct labeled Conway graphs either lose exactly 24 edges or lose at least
30. Consequently every graph with at least 664 edges has at most two Conway
completions. Each edge count from 664 through 669 admits a graph with exactly
two completions whenever a Conway graph exists.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConwayTrade

/-! ## Incidences of two paired rows and a third dense row -/

theorem paired_rows_and_third {G : Graph} (g : Regular G) {D : Finset V} {x z w : V}
    (xz : x≠z) (xw : x≠w) (zw : z≠w) (agree : ∀ i∉D, a G x i=a G z i)
    (hxD : x∈D) (hzD : z∈D) (hwD : w∈D) (dense : 12 ≤ hit G D w) : 33 ≤ D.card := by
  let f := fun i => (a G x i-a G z i)^2
  have pt (i : V) : f i + (if i∈D then a G w i else 0) ≤ (if i∈D then 1 else 0 : ℤ) +
      a G x i*a G w i+a G z i*a G w i := by
    by_cases inside : i∈D
    · rcases a_cases G x i with hx|hx <;> rcases a_cases G z i with hz|hz <;>
        rcases a_cases G w i with hw|hw <;> norm_num [f,inside,hx,hz,hw]
    · have eq := agree i inside
      rcases a_cases G z i with hz|hz <;> rcases a_cases G w i with hw|hw <;>
        norm_num [f,inside,eq,hz,hw]
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => pt i
  have row : ∑ i, f i=24+2*a G x z := row_distance g xz
  have col : ∑ i∈D, a G w i=hit G D w :=
    Finset.sum_congr rfl fun i _ => a_symm G w i
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem_eq,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← c_eq,row,col] at sum
  have xcap := c_le g xw
  have zcap := c_le g zw
  by_cases edge : a G x z=1
  · omega
  have xzero : a G x z=0 := (a_cases G x z).resolve_right edge
  have diag (i : V) : a G i i=0 := by simp [a]
  have missing : ∃ t∈D, f t=0 ∧ a G w t=0 := by
    by_cases wx : a G w x=0
    · exact ⟨x,hxD,by simp [f,diag,a_symm G z x,xzero],wx⟩
    by_cases wz : a G w z=0
    · exact ⟨z,hzD,by simp [f,diag,xzero],wz⟩
    have a1 := (a_cases G w x).resolve_left wx
    have a2 := (a_cases G w z).resolve_left wz
    exact ⟨w,hwD,by simp [f,a_symm G x w,a_symm G z w,a1,a2],diag w⟩
  obtain ⟨t,ht,ft,wt⟩ := missing
  have extra (i : V) :
      (f i + (if i∈D then a G w i else 0)) + (if i=t then 1 else 0) ≤
      (if i∈D then 1 else 0 : ℤ) + a G x i*a G w i+a G z i*a G w i := by
    by_cases it : i=t
    · subst i; simp [ht,ft,wt]
    · simpa [it] using pt i
  have more := Finset.sum_le_sum (s:=Finset.univ) fun i _ => extra i
  have singleton : (∑ i : V, (if i=t then 1 else 0 : ℤ))=1 := by simp
  rw [Finset.sum_add_distrib,singleton] at more
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem_eq,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter,← c_eq,row,col] at more
  omega

theorem small_core {G H : Graph} (g : Regular G) (h : Regular H) (ne : G≠H)
    (small : size (G\H) ≤ 29) : (denseCore G H).card = 2 := by
  let D := support G H
  let R := denseCore G H
  have probe (n : ℕ) (j : ℤ) (hj : 0 ≤ j) (room : n ≤ R.card) :
      24*j*n ≤ 2*(n : ℤ)*(n-1) + j*(j+1)*D.card := by
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq room
    simpa only [card] using dense_rows_bound g D S (fun x hx => (Finset.mem_filter.mp (sub hx)).2) j hj
  have limit := support_le_twice g h
  change D.card ≤ _ at limit
  have cost : D.card ≤ size (G\H)+R.card := by
    have := support_cost_with_excess g h (0:V)
    change 2*D.card+_ ≤ 2*(size (G\H)+R.card) at this
    omega
  have b23 : R.card ≤ 23 := by
    by_contra! large
    have := probe 24 4 (by decide) (by omega)
    omega
  have b17 : R.card ≤ 17 := by
    by_contra! large
    have := probe 18 3 (by decide) (by omega)
    omega
  have b8 : R.card ≤ 8 := by
    by_contra! large
    have := probe 9 2 (by decide) (by omega)
    omega
  have b4 : R.card ≤ 4 := by
    by_contra! large
    have := probe 5 1 (by decide) (by omega)
    omega
  have b3 : R.card ≤ 3 := by
    by_contra! large
    have := probe 4 1 (by decide) (by omega)
    omega
  obtain ⟨y,_,one⟩ := some_leaf_before_30 g h ne (by omega)
  obtain ⟨x,z,xz,hx,hz,_,_,agree⟩ := low_core g h one
  have sub : ({x,z}:Finset V)⊆R := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hz)
  have eq : R={x,z} := by
    by_contra diff
    obtain ⟨w,hw,nw⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm diff⟩)
    have xw : x≠w := by intro e; subst w; simp at nw
    have zw : z≠w := by intro e; subst w; simp at nw
    have many : 33 ≤ D.card := paired_rows_and_third g xz xw zw agree
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
    omega
  change R.card=2
  simp [eq,xz]

/-! ## Vertices outside the two dense rows -/

theorem exceptional_budget {G H : Graph} (g : Regular G) (h : Regular H) (E : Finset V)
    (within : E ⊆ support G H \ denseCore G H) (large : ∀ y∈E, 4 ≤ (red G H y).card) :
    (support G H).card + E.card ≤ size (G\H) + (denseCore G H).card := by
  let D := support G H
  let R := denseCore G H
  let L := leaves G H
  let r := fun x => (red G H x).card
  have sub : R ⊆ D := Finset.filter_subset _ _
  have lb : L.card ≤ ∑ x∈R, r x := low_incidence_bound g h
  have pt (x) (hx : x∈D\R) : 2+(if x∈E then 2 else 0) ≤ r x+(if x∈L then 1 else 0) := by
    have hd := (Finset.mem_sdiff.mp hx).1
    have pos : 0<r x := (support_pos g h x).mp hd
    by_cases he : x∈E
    · have big := large x he
      change 4 ≤ r x at big
      simp only [if_pos he]; split <;> omega
    · simp only [if_neg he,add_zero]
      by_cases hl : x∈L
      · simp [hl]; omega
      · have neq : r x ≠ 1 := fun e => hl (Finset.mem_filter.mpr ⟨hd,e⟩)
        simp [hl]; omega
  have point := Finset.sum_le_sum (s:=D\R) pt
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_ite_mem,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at point
  have cardE : ((D\R) ∩ E).card = E.card := congrArg Finset.card (Finset.inter_eq_right.mpr (show E ⊆ D\R from within))
  have num : ((D\R).filter (fun x => x∈L)).card ≤ L.card := Finset.card_le_card
    fun _ hx => (Finset.mem_filter.mp hx).2
  have sums := Finset.sum_sdiff (f:=r) sub
  have whole := sum_on_support G H
  change (∑ x∈D,r x)=_ at whole
  have cards := Finset.card_sdiff_add_card_eq_card sub
  change D.card + E.card ≤ size (G\H) + R.card
  omega

theorem red_comm (G H : Graph) (x y : V) : x∈red G H y ↔ y∈red G H x := by
  simp [red,G.adj_comm x y,H.adj_comm x y]

theorem low_outside_small_core {G H : Graph} (g : Regular G) (h : Regular H) (ne : G≠H)
    (small : size (G\H) ≤ 29) :
    ∀ w∈support G H \ denseCore G H, (red G H w).card=1 := by
  let D := support G H
  let R := denseCore G H
  let r := fun y => (red G H y).card
  let E := (D\R).filter fun y => r y≠1
  have cr : R.card=2 := small_core g h ne small
  have cost : D.card ≤ size (G\H)+R.card := by
    have := support_cost_with_excess g h (0:V)
    change 2*D.card+_ ≤ 2*(size (G\H)+R.card) at this
    omega
  obtain ⟨y,_,one⟩ := some_leaf_before_30 g h ne (by omega)
  have lower : 26 ≤ D.card := low_forces_support g h one
  have big (v) (hv : v∈E) : 4 ≤ r v := by
    have out := (Finset.mem_filter.mp hv).1
    have nv := (Finset.mem_filter.mp hv).2
    change r v ≠ 1 at nv
    have pos : 0 < r v := (support_pos g h v).mp (Finset.mem_sdiff.mp out).1
    by_contra! few
    have alt : r v=2 ∨ r v=3 := by omega
    have test : 30*(r v:ℤ)-6*(r v:ℤ)^2 ≤ D.card := support_quadratic g h v
    rcases alt with e|e <;> rw [e] at test <;> norm_num at test <;> omega
  have budget : D.card+E.card ≤ size (G\H)+R.card :=
    exceptional_budget g h E (Finset.filter_subset _ _) big
  intro w hw
  by_contra! notLow
  have wE : w∈E := Finset.mem_filter.mpr ⟨hw,notLow⟩
  have outside := (Finset.mem_sdiff.mp hw).2
  let X := red G H w
  let Y := red H G w
  have xy : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hz =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hz).1
  have changed : X∪Y ⊆ R∪E := by
    intro v hv
    by_cases inside : v∈R
    · exact Finset.mem_union_left _ inside
    apply Finset.mem_union_right
    have vv := Finset.mem_union.mp hv
    have d : v∈D := by
      rcases vv with x|y
      · exact (edge_changed x).1
      · change v∈support G H
        rw [← support_swap G H]
        exact (edge_changed y).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨d,inside⟩,?_⟩
    intro isLow
    obtain ⟨u,vv',_,ur,vr,re,bl,_⟩ := low_core g h isLow
    rcases vv with redMem|blueMem
    · have member := (red_comm G H v w).mp redMem
      rw [re] at member
      exact outside ((Finset.mem_singleton.mp member).symm ▸ ur)
    · have member := (red_comm H G v w).mp blueMem
      rw [bl] at member
      exact outside ((Finset.mem_singleton.mp member).symm ▸ vr)
  have num := (Finset.card_le_card changed).trans (Finset.card_union_le R E)
  rw [Finset.card_union_of_disjoint xy] at num
  have same : X.card=Y.card := red_card_symm g h w
  have four : 4 ≤ X.card := big w wE
  omega

/-! ## Lost edge counts and completion multiplicity -/

/-- Distinct labeled Conway graphs within 29 lost edges are precisely distance-24 neighbors. -/
theorem gap_after_24 {G H : Graph} (g : Regular G) (h : Regular H) (ne : G≠H)
    (bound : size (G\H)≤29) : size (G\H)=24 := by
  obtain ⟨y,_,one⟩ := some_leaf_before_30 g h ne (by omega)
  obtain ⟨x,z,xz,hx,hz,_,_,agree⟩ := low_core g h one
  have cr := small_core g h ne bound
  have core : denseCore G H={x,z} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hz)) (by simp [cr,xz])).symm
  rw [recover_swap g h xz core (low_outside_small_core g h ne bound) agree]
  exact swap_distance g xz

theorem one_row_degree_le_size (G : Graph) (i : V) : (G.neighborSet i).ncard ≤ size G := by
  calc
    _ = G.degree i := by rw [← G.card_neighborSet_eq_degree,Set.fintypeCard_eq_ncard]
    _ ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset i
    _ = _ := by rw [size,← G.coe_edgeFinset,Set.ncard_coe_finset]

theorem local_loss_bound {B G H : Graph} (bg : B≤G) (bh : B≤H) (g : Regular G)
    (large : 664 ≤ size B) (s : size (G\H)=24) (i : V) :
    (red G H i).card ≤ (red G B i).card ∧ (red G B i).card ≤ (red G H i).card+5 := by
  let A := G\H
  let U := G\B
  have inc : A ≤ U := by
    intro x y edge
    exact ⟨edge.1,fun hB => edge.2 (bh hB)⟩
  have sub : A.neighborSet i ⊆ U.neighborSet i := fun _ hj => inc hj
  have maxU : size U ≤ 29 := by
    change (G\B).edgeSet.ncard ≤ 29
    rw [SimpleGraph.edgeSet_sdiff,Set.ncard_sdiff (SimpleGraph.edgeSet_mono bg)]
    have card := regular_size g
    change G.edgeSet.ncard=693 at card
    change 664 ≤ B.edgeSet.ncard at large
    omega
  have delta : size (U\A) ≤ 5 := by
    change (U\A).edgeSet.ncard ≤ 5
    rw [SimpleGraph.edgeSet_sdiff,Set.ncard_sdiff (SimpleGraph.edgeSet_mono inc)]
    change size U - size A ≤ 5
    change size A=24 at s
    omega
  rw [red_set,red_set]
  change (A.neighborSet i).ncard ≤ (U.neighborSet i).ncard ∧ _
  refine ⟨Set.ncard_le_ncard sub,?_⟩
  have rem := Set.ncard_sdiff_add_ncard_of_subset sub
  have e : U.neighborSet i \ A.neighborSet i = (U\A).neighborSet i := by ext j; rfl
  rw [e] at rem
  have max := (one_row_degree_le_size (U\A) i).trans delta
  change (U.neighborSet i).ncard ≤ (A.neighborSet i).ncard+5
  omega

theorem heavy_vertex_loses_twelve {G H : Graph} (g : Regular G) (h : Regular H)
    (dist : size (G\H)=24) {i : V} (heavy : 1<(red G H i).card) : (red G H i).card=12 := by
  obtain ⟨d,cr,low⟩ := equality_profile g h (different_at_24 dist) dist
  obtain ⟨x,z,ne,core⟩ := Finset.card_eq_two.mp cr
  obtain ⟨hx,hz,high⟩ := exceptional_degrees g h ne core d low dist
  rcases (high i).mp heavy with eq|eq
  · exact eq ▸ hx
  · exact eq ▸ hz

theorem second_completion_from_664 {B G H J : Graph} (large : 664 ≤ size B)
    (bg : B≤G) (bh : B≤H) (bj : B≤J) (g : Regular G) (h : Regular H) (j : Regular J)
    (gh : G≠H) (gj : G≠J) : H=J := by
  have distance (K : Graph) (bk : B≤K) (k : Regular K) (ne : G≠K) : size (G\K)=24 := by
    apply gap_after_24 g k ne
    have bound : (G.edgeSet\K.edgeSet).ncard ≤ (G.edgeSet\B.edgeSet).ncard :=
      Set.ncard_le_ncard fun _ hx => ⟨hx.1,fun hb => hx.2 (SimpleGraph.edgeSet_mono bk hb)⟩
    rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono bg)] at bound
    change _ ≤ size G-size B at bound
    rw [regular_size g] at bound
    change (G\K).edgeSet.ncard ≤ 29
    rw [SimpleGraph.edgeSet_sdiff]
    omega
  have dh := distance H bh h gh
  have dj := distance J bj j gj
  obtain ⟨x,z,xz,repH,highH⟩ := minimum_iff_swap_direction g h gh dh
  obtain ⟨u,v,_,repJ,highJ⟩ := minimum_iff_swap_direction g j gj dj
  have pair (i : V) (a : i=x ∨ i=z) : i∈({u,v}:Finset V) := by
    have twelve := heavy_vertex_loses_twelve g h dh ((highH i).mpr a)
    have first := (local_loss_bound bg bh g large dh i).1
    have second := (local_loss_bound bg bj g large dj i).2
    simpa using (highJ i).mp (by omega)
  have perms := same_swap xz (pair x (Or.inl rfl)) (pair z (Or.inr rfl))
  rw [repH,repJ,perms]

/-- Any graph on these labels with at least 664 edges has at most two Conway completions. -/
theorem at_most_two_from_664 {B : Graph} (sizeB : 664 ≤ size B) : (completions B).ncard ≤ 2 :=
  at_most_two_from_rigidity fun bg bh bj g h j gh gj => second_completion_from_664 sizeB bg bh bj g h j gh gj

theorem subgraph_of_size (B : Graph) (m : ℕ) (hm : m ≤ size B) : ∃ A : Graph, A≤B ∧ size A=m := by
  have enough : m ≤ B.edgeFinset.card := by simpa only [size,← B.coe_edgeFinset,Set.ncard_coe_finset] using hm
  obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq enough
  let A : Graph := SimpleGraph.fromEdgeSet (t : Set (Sym2 V))
  have incl : (t : Set (Sym2 V))⊆B.edgeSet := fun e he => by
    simpa only [SimpleGraph.mem_edgeFinset] using sub he
  have eq : A.edgeSet=(t : Set (Sym2 V)) := by
    change (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).edgeSet=_
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun h => h.1,fun he => ⟨he,B.not_isDiag_of_mem_edgeSet (incl he)⟩⟩
  refine ⟨A,SimpleGraph.edgeSet_subset_edgeSet.mp (eq ▸ incl),?_⟩
  rw [size,eq,Set.ncard_coe_finset,card]

/-- At every edge count from 664 through 669 the maximum of two completions
is attained if a Conway graph exists. -/
theorem exactly_two_from_664_to_669 {G : Graph} (g : Regular G) (m : ℕ) (lo : 664 ≤ m)
    (hi : m ≤ 669) : ∃ B : Graph, size B=m ∧ (completions B).ncard=2 := by
  obtain ⟨A,card,count⟩ := exactly_two_at_669 g
  obtain ⟨B,sub,sm⟩ := subgraph_of_size A m (by omega)
  have inc : completions A ⊆ completions B := by
    rintro H ⟨le,reg⟩
    exact ⟨sub.trans le,reg⟩
  have lower := Set.ncard_le_ncard inc
  rw [count] at lower
  exact ⟨B,sm,le_antisymm (at_most_two_from_664 (by omega)) lower⟩

end ConwayTrade

#print axioms ConwayTrade.paired_rows_and_third
#print axioms ConwayTrade.small_core
#print axioms ConwayTrade.exceptional_budget
#print axioms ConwayTrade.low_outside_small_core
#print axioms ConwayTrade.gap_after_24
#print axioms ConwayTrade.local_loss_bound
#print axioms ConwayTrade.second_completion_from_664
#print axioms ConwayTrade.at_most_two_from_664
#print axioms ConwayTrade.exactly_two_from_664_to_669
