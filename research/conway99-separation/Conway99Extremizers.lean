import Conway99Distance

/-! # Extremal pairs of Conway graphs and their common subgraphs

Every pair attaining maximum overlap differs by a single transposition.
The two exceptional labels are intrinsic to the pair. Any graph with 669
edges has at most two completions, and a Conway graph has 4,851 nearest
labeled companions, one for each unordered pair of labels.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConwayTrade

/-! ## Equality in the incidence bounds -/

theorem equality_profile {G H : Graph} (g : Regular G) (h : Regular H) (ne : G≠H)
    (s : size (G\H)=24) :
    (support G H).card=26 ∧ (denseCore G H).card=2 ∧
    ∀ y∈support G H \ denseCore G H, (red G H y).card=1 := by
  let D := support G H
  let R := denseCore G H
  have probe (n : ℕ) (j : ℤ) (hj : 0 ≤ j) (room : n ≤ R.card) :
      24*j*n ≤ 2*(n : ℤ)*(n-1) + j*(j+1)*D.card := by
    obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq room
    simpa only [card] using dense_rows_bound g D S (fun x hx => (Finset.mem_filter.mp (sub hx)).2) j hj
  have b48 := support_le_twice g h
  change D.card ≤ _ at b48
  have cost : D.card ≤ 24+R.card := by
    have := support_cost_with_excess g h (0:V)
    change 2*D.card+_ ≤ 2*(size (G\H)+R.card) at this
    omega
  have r9 : R.card ≤ 9 := by
    by_contra! large
    have := probe 10 2 (by decide) (by omega)
    omega
  have r3 : R.card ≤ 3 := by
    by_contra! large
    have := probe 4 1 (by decide) (by omega)
    omega
  have r2 : R.card ≤ 2 := by
    by_contra! large
    have := probe 3 1 (by decide) (by omega)
    omega
  obtain ⟨y,_,one⟩ := exists_low_up_to_24 g h ne s.le
  have lo : 26 ≤ D.card := low_forces_support g h one
  have d26 : D.card=26 := by omega
  have core2 : R.card=2 := by omega
  refine ⟨d26,core2,?_⟩
  intro w hw
  have pos := (support_pos g h w).mp (Finset.mem_sdiff.mp hw).1
  have cap : (red G H w).card ≤ 2 := by
    by_contra! big
    have test := support_cost_with_excess g h w
    rw [if_pos ⟨hw,big⟩,s,d26,core2] at test
    omega
  by_contra! many
  have two : (red G H w).card=2 := by omega
  have test := support_quadratic g h w
  rw [two,d26] at test
  norm_num at test

/-! ## Recovering the transposition from the two exceptional rows -/

theorem singleton_exchange {G H : Graph} {y u v : V}
    (r : red G H y={u}) (b : red H G y={v}) (j : V) :
    H.Adj y j ↔ G.Adj y (Equiv.swap u v j) := by
  have atU : G.Adj y u ∧ ¬H.Adj y u := by
    have hu : u∈red G H y := r ▸ Finset.mem_singleton_self _
    simpa [red] using hu
  have atV : H.Adj y v ∧ ¬G.Adj y v := by
    have hv : v∈red H G y := b ▸ Finset.mem_singleton_self _
    simpa [red] using hv
  by_cases ju : j=u
  · subst j; simp [atU,atV]
  by_cases jv : j=v
  · subst j; simp [atU,atV]
  rw [Equiv.swap_apply_of_ne_of_ne ju jv]
  constructor
  · intro h
    by_contra no
    have hy : j∈red H G y := by simpa [red] using And.intro h no
    exact jv (Finset.mem_singleton.mp (b ▸ hy))
  · intro h
    by_contra no
    have hy : j∈red G H y := by simpa [red] using And.intro h no
    exact ju (Finset.mem_singleton.mp (r ▸ hy))

theorem same_swap {u v x z : V} (ne : u≠v) (hu : u∈({x,z}:Finset V))
    (hv : v∈({x,z}:Finset V)) : Equiv.swap u v = Equiv.swap x z := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with h|h <;> rcases hv with e|e <;> rw [h,e] at ne ⊢
  all_goals first | exact (ne rfl).elim | rfl | exact Equiv.swap_comm ..

theorem low_core {G H : Graph} (g : Regular G) (h : Regular H) {y : V}
    (one : (red G H y).card=1) :
    ∃ x z : V, x≠z ∧ x∈denseCore G H ∧ z∈denseCore G H ∧
      red G H y={x} ∧ red H G y={z} ∧ ∀ i∉support G H, a G x i=a G z i := by
  obtain ⟨x,z,r,b,ne,hx,hz,eq⟩ := low_partners g h one
  exact ⟨x,z,ne,Finset.mem_filter.mpr ⟨hx,partner_internal g ne eq⟩,
    Finset.mem_filter.mpr ⟨hz,partner_internal g ne.symm fun i hi => (eq i hi).symm⟩,r,b,eq⟩

theorem rows_force_equality {G H : Graph} (g : Regular G) (h : Regular H) {x z : V} (ne : x≠z)
    (rows : ∀ i, i≠x → i≠z → G.neighborFinset i=H.neighborFinset i) : G=H := by
  by_contra neq
  obtain ⟨i,hi⟩ := support_nonempty neq
  have pos := (support_pos g h i).mp hi
  have degree := support_degree g h hi
  have sub : support G H ⊆ ({x,z} : Finset V) := by
    intro j hj
    by_contra no
    have jx : j≠x := fun eq => no (eq ▸ Finset.mem_insert_self ..)
    have jz : j≠z := by intro eq; subst j; simp at no
    exact mem_support.mp hj (rows j jx jz)
  have cap := Finset.card_le_card sub
  simp [ne] at cap
  omega

theorem exceptional_degrees {G H : Graph} (g : Regular G) (h : Regular H) {x z : V}
    (ne : x≠z) (core : denseCore G H={x,z}) (d : (support G H).card=26)
    (low : ∀ i∈support G H \ denseCore G H, (red G H i).card=1)
    (s : size (G\H)=24) :
    (red G H x).card=12 ∧ (red G H z).card=12 ∧ (∀ i, 1 < (red G H i).card ↔ i=x ∨ i=z) := by
  let D := support G H
  let R := denseCore G H
  let a' := fun i => (red G H i).card
  have sub : R ⊆ D := Finset.filter_subset _ _
  have cr : R.card=2 := by change (denseCore G H).card=2; simp [core,ne]
  have out := Finset.card_sdiff_add_card_eq_card sub
  have cd : D.card=26 := d
  have num : (D\R).card=24 := by omega
  have cout : ∑ i∈D\R, a' i = 24 := calc
    _ = ∑ _i∈D\R, (1:ℕ) := Finset.sum_congr rfl low
    _ = _ := by simp [num]
  have xs : x∈R := by change x∈denseCore G H; simp [core]
  have zs : z∈R := by change z∈denseCore G H; simp [core]
  have caps (v) (hv : v∈R) : a' v ≤ 12 := by
    have bound := support_degree g h (sub hv)
    change 2*a' v+1 ≤ D.card at bound
    omega
  have split := Finset.sum_sdiff (f:=a') sub
  have tw : ∑ i∈R, a' i = a' x+a' z := by change ∑ i∈denseCore G H, a' i = _; simp [core,ne]
  have total := sum_on_support G H
  change (∑ i∈D, a' i)=_ at total
  rw [cout,tw,total,s] at split
  have cx := caps x xs
  have cz := caps z zs
  refine ⟨(by change a' x=12; omega),(by change a' z=12; omega),?_⟩
  intro i
  change 1 < a' i ↔ _
  constructor
  · intro large
    by_contra none
    have iout : i∉R := by change i∉denseCore G H; simpa [core] using none
    have iD : i∈D := (support_pos g h i).mpr (by change 0<a' i; omega)
    have one : a' i=1 := low i (Finset.mem_sdiff.mpr ⟨iD,iout⟩)
    omega
  · rintro (rfl|rfl) <;> omega

theorem high_degree_pair {G H : Graph} (g : Regular G) (h : Regular H) {x z : V}
    (ne : x≠z) (core : denseCore G H={x,z}) (d : (support G H).card=26)
    (low : ∀ i∈support G H \ denseCore G H, (red G H i).card=1)
    (s : size (G\H)=24) :
    ∀ i, 1 < (red G H i).card ↔ i=x ∨ i=z :=
  (exceptional_degrees g h ne core d low s).2.2

theorem recover_swap {G H : Graph} (g : Regular G) (h : Regular H) {x z : V} (ne : x≠z)
    (core : denseCore G H={x,z}) (low : ∀ i∈support G H \ denseCore G H, (red G H i).card=1)
    (agree : ∀ i∉support G H, a G x i=a G z i) : H=G.comap (Equiv.swap x z) := by
  apply rows_force_equality h (relabel_regular g _) ne
  intro i ix iz
  ext j
  simp only [SimpleGraph.mem_neighborFinset,SimpleGraph.comap_adj,Equiv.swap_apply_of_ne_of_ne ix iz]
  by_cases di : i∈support G H
  · have out : i∉denseCore G H := by simp [core,ix,iz]
    obtain ⟨u,v,une,hu,hv,er,eb,_⟩ := low_core g h (low i (Finset.mem_sdiff.mpr ⟨di,out⟩))
    have swap := same_swap une (core ▸ hu) (core ▸ hv)
    rw [← swap]
    exact singleton_exchange er eb j
  · have same : G.neighborFinset i=H.neighborFinset i :=
      Classical.not_not.mp fun n => di (mem_support.mpr n)
    have row (j) : H.Adj i j ↔ G.Adj i j := by rw [← H.mem_neighborFinset,← G.mem_neighborFinset,same]
    have link : G.Adj i x ↔ G.Adj i z := by
      have he := agree i di
      by_cases left : G.Adj i x <;> by_cases right : G.Adj i z <;>
        simp_all [a,G.adj_comm x i,G.adj_comm z i]
    rw [row]
    by_cases jx : j=x
    · subst j; simpa using link
    by_cases jz : j=z
    · subst j; simpa using link.symm
    rw [Equiv.swap_apply_of_ne_of_ne jx jz]

/-- Every pair attaining the 24-edge distance is a single transposition.
The two transposed labels are canonically identified by their lost degrees. -/
theorem minimum_iff_swap_direction {G H : Graph} (g : Regular G) (h : Regular H) (neq : G≠H)
    (s : size (G\H)=24) : ∃ x z : V, x≠z ∧ H=G.comap (Equiv.swap x z) ∧
    ∀ i, 1 < (red G H i).card ↔ i=x ∨ i=z := by
  obtain ⟨d,cr,low⟩ := equality_profile g h neq s
  obtain ⟨y,_,one⟩ := exists_low_up_to_24 g h neq s.le
  obtain ⟨x,z,ne,hx,hz,_,_,agree⟩ := low_core g h one
  have core : denseCore G H={x,z} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hz)) (by simp [cr,ne])).symm
  refine ⟨x,z,ne,?_,high_degree_pair g h ne core d low s⟩
  exact recover_swap g h ne core low agree

/-! ## The number of completions of a 669-edge graph -/

theorem tight_common_subgraph {B G H : Graph} (bg : B≤G) (bh : B≤H) (g : Regular G) (h : Regular H)
    (ne : G≠H) (sizeB : 669 ≤ size B) : G⊓H=B ∧ size (G\H)=24 := by
  have cap := maximum_overlap g h ne
  have contain : B≤G⊓H := le_inf bg bh
  have same := Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono contain) (cap.trans sizeB)
  have intersection : G⊓H=B := (SimpleGraph.edgeSet_inj.mp same).symm
  have parts : size (G⊓H)+size (G\H)=size G := by
    simp only [size,SimpleGraph.edgeSet_inf,SimpleGraph.edgeSet_sdiff]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard G.edgeSet H.edgeSet
  rw [regular_size g,intersection] at parts
  rw [intersection] at cap
  exact ⟨intersection,by omega⟩

theorem second_completion_unique {B G H J : Graph} (sizeB : 669 ≤ size B)
    (bg : B≤G) (bh : B≤H) (bj : B≤J) (g : Regular G) (h : Regular H) (j : Regular J)
    (gh : G≠H) (gj : G≠J) : H=J := by
  obtain ⟨commonH,dH⟩ := tight_common_subgraph bg bh g h gh sizeB
  obtain ⟨commonJ,dJ⟩ := tight_common_subgraph bg bj g j gj sizeB
  have eq := commonH.trans commonJ.symm
  have redEq (i : V) : red G H i = red G J i := by
    ext w
    simp only [red,Finset.mem_sdiff,SimpleGraph.mem_neighborFinset]
    have ij : (G.Adj i w ∧ H.Adj i w) ↔ (G.Adj i w ∧ J.Adj i w) := by
      change (G⊓H).Adj i w ↔ (G⊓J).Adj i w
      rw [eq]
    tauto
  obtain ⟨x,z,ne,repH,highH⟩ := minimum_iff_swap_direction g h gh dH
  obtain ⟨u,v,_,repJ,highJ⟩ := minimum_iff_swap_direction g j gj dJ
  have pair (i : V) (mem : i=x ∨ i=z) : i∈({u,v}:Finset V) := by
    have large := (highH i).mpr mem
    rw [redEq] at large
    simpa using (highJ i).mp large
  have perms := same_swap ne (pair x (Or.inl rfl)) (pair z (Or.inr rfl))
  rw [repH,repJ,perms]

def completions (B : Graph) : Set Graph := {G | B≤G ∧ Regular G}

theorem at_most_two_from_rigidity {B : Graph}
    (rigid : ∀ {G H J : Graph}, B≤G → B≤H → B≤J → Regular G → Regular H → Regular J →
      G≠H → G≠J → H=J) :
    (completions B).ncard ≤ 2 := by
  by_cases empty : completions B=∅
  · simp [empty]
  obtain ⟨G,bg,g⟩ := Set.nonempty_iff_ne_empty.mpr empty
  by_cases onlyG : ∀ H∈completions B, H=G
  · have sub : completions B ⊆ {G} := fun _ hi => onlyG _ hi
    have bound := Set.ncard_le_ncard sub
    simpa using bound.trans (by simp : ({G}:Set Graph).ncard ≤ 2)
  push Not at onlyG
  obtain ⟨H,⟨bh,h⟩,hg⟩ := onlyG
  have sub : completions B ⊆ {G,H} := by
    rintro J ⟨bj,j⟩
    by_cases eq : J=G
    · simp [eq]
    · have same := rigid bg bh bj g h j (Ne.symm hg) (Ne.symm eq)
      simp [same]
  exact (Set.ncard_le_ncard sub).trans (Set.ncard_pair hg.symm).le

/-- Even at the first ambiguous edge count, there are at most two completions. -/
theorem at_most_two_completions {B : Graph} (sizeB : 669 ≤ size B) :
    (completions B).ncard ≤ 2 :=
  at_most_two_from_rigidity fun bg bh bj g h j gh gj => second_completion_unique sizeB bg bh bj g h j gh gj

/-- A transposition intersection realizes exactly two distinct completions. -/
theorem exactly_two_at_669 {G : Graph} (g : Regular G) :
    ∃ B : Graph, size B=669 ∧ (completions B).ncard=2 := by
  obtain ⟨B,H,card,bg,bh,h,ne⟩ := two_completions_at_669 g
  refine ⟨B,card,le_antisymm (at_most_two_completions card.ge) ?_⟩
  have sub : ({G,H}:Set Graph) ⊆ completions B := by
    intro J mem
    rcases mem with e|e
    · exact e ▸ ⟨bg,g⟩
    · have eq : J=H := e
      exact eq ▸ ⟨bh,h⟩
  simpa [Set.ncard_pair ne] using Set.ncard_le_ncard sub

/-! ## Bijection with the unordered pairs of labels -/

def highVertices (G H : Graph) : Finset V := Finset.univ.filter fun i => 1 < (red G H i).card

def nearest (G : Graph) : Set Graph := {H | Regular H ∧ size (G\H)=24}

theorem different_at_24 {G H : Graph} (s : size (G\H)=24) : G≠H := by
  intro eq
  rw [← eq] at s
  simp [size] at s

theorem nearest_pair {G H : Graph} (g : Regular G) (hn : H ∈ nearest G) :
    ∃ x z : V, x≠z ∧ H=G.comap (Equiv.swap x z) ∧ highVertices G H={x,z} := by
  obtain ⟨h,s⟩ := hn
  obtain ⟨x,z,ne,eq,high⟩ := minimum_iff_swap_direction g h (different_at_24 s) s
  refine ⟨x,z,ne,eq,?_⟩
  ext i
  simpa [highVertices] using high i

theorem outside_swap_degree (G : Graph) {x z i : V} (ix : i≠x) (iz : i≠z) :
    (red G (G.comap (Equiv.swap x z)) i).card ≤ 1 := by
  let H := G.comap (Equiv.swap x z)
  have fixed := @Equiv.swap_apply_of_ne_of_ne V _ x z i ix iz
  have pair (j) (hj : j∈red G H i) : j=x ∨ j=z := by
    by_contra! no
    have jfixed := Equiv.swap_apply_of_ne_of_ne no.1 no.2
    simp [red,H,fixed,jfixed] at hj
  by_cases member : G.Adj i x
  · have sub : red G H i ⊆ {x} := by
      intro j hj
      rcases pair j hj with eq|eq
      · exact Finset.mem_singleton.mpr eq
      · subst j
        simp [red,H,fixed,member] at hj
    simpa using Finset.card_le_card sub
  · have sub : red G H i ⊆ {z} := by
      intro j hj
      rcases pair j hj with eq|eq
      · subst j
        simp [red,member] at hj
      · exact Finset.mem_singleton.mpr eq
    simpa using Finset.card_le_card sub

theorem high_at_swap {G : Graph} (g : Regular G) {x z : V} (ne : x≠z) :
    highVertices G (G.comap (Equiv.swap x z))={x,z} := by
  let H := G.comap (Equiv.swap x z)
  obtain ⟨u,v,uv,_,high⟩ := nearest_pair g (H:=H) ⟨relabel_regular g _,swap_distance g ne⟩
  have sub : highVertices G H ⊆ {x,z} := by
    intro i hi
    have large := (Finset.mem_filter.mp hi).2
    by_contra! no
    have ix : i≠x := fun eq => no (eq ▸ Finset.mem_insert_self ..)
    have iz : i≠z := by intro eq; subst i; simp at no
    exact (outside_swap_degree G ix iz).not_gt large
  apply Finset.eq_of_subset_of_card_le sub
  rw [high]
  simp [ne,uv]

/-- The nearest distinct labeled Conway graphs to an existing one are in bijection
with the unordered pairs of labels, via the vertices losing more than one edge. -/
theorem nearest_pair_bijection {G : Graph} (g : Regular G) :
    Set.BijOn (highVertices G) (nearest G) ↑(Finset.univ.powersetCard 2 : Finset (Finset V)) := by
  refine ⟨?_,?_,?_⟩
  · intro H mem
    obtain ⟨x,z,ne,_,e⟩ := nearest_pair g mem
    simp [e,ne]
  · intro H hH J hJ same
    obtain ⟨x,z,ne,repH,hiH⟩ := nearest_pair g hH
    obtain ⟨u,v,_,repJ,hiJ⟩ := nearest_pair g hJ
    have pair : ({x,z}:Finset V)={u,v} := hiH.symm.trans (same.trans hiJ)
    have sw := same_swap ne (pair ▸ Finset.mem_insert_self x ({z}:Finset V))
      (pair ▸ (show z∈({x,z}:Finset V) by simp))
    rw [repH,repJ,sw]
  · intro P hp
    obtain ⟨x,z,ne,form⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    exact ⟨G.comap (Equiv.swap x z), ⟨relabel_regular g _,swap_distance g ne⟩,
      (high_at_swap g ne).trans form.symm⟩

theorem nearest_iff_transposition {G H : Graph} (g : Regular G) :
    H ∈ nearest G ↔ ∃ x z : V, x ≠ z ∧ H = G.comap (Equiv.swap x z) := by
  constructor
  · intro hn
    obtain ⟨x,z,ne,eq,_⟩ := nearest_pair g hn
    exact ⟨x,z,ne,eq⟩
  · rintro ⟨x,z,ne,rfl⟩
    exact ⟨relabel_regular g _,swap_distance g ne⟩

theorem nearest_graph_count {G : Graph} (g : Regular G) : (nearest G).ncard=4851 := by
  have count := (nearest_pair_bijection g).ncard_eq
  rw [Set.ncard_coe_finset,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at count
  exact count.trans (by decide)

end ConwayTrade

#print axioms ConwayTrade.equality_profile
#print axioms ConwayTrade.minimum_iff_swap_direction
#print axioms ConwayTrade.second_completion_unique
#print axioms ConwayTrade.at_most_two_completions
#print axioms ConwayTrade.exactly_two_at_669
#print axioms ConwayTrade.nearest_iff_transposition
#print axioms ConwayTrade.nearest_pair_bijection
#print axioms ConwayTrade.nearest_graph_count
