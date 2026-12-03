import Mathlib

/-! # Completing 691- and 692-edge Conway packings

The final theorems give explicit existential witnesses for the one or two edges that
are missing from a strongly regular graph with parameters (99,14,1,2). They assume
only the edge count and the two upper bounds on common neighbors. All vertices stay
in place. See the accompanying README for the argument and source attribution.

The underlying Conway existence problem is open. This is a conditional completion theorem.
-/

namespace ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V]


/-- Integer adjacency indicator. -/
def a (G : SimpleGraph V) (x y : V) : ℤ := if G.Adj x y then 1 else 0
/-- Common-neighbor count. -/
def c (G : SimpleGraph V) (x y : V) : ℤ := (G.neighborSet x ∩ G.neighborSet y).ncard
/-- Degree deficit relative to the prescribed regular degree. -/
def d (k : ℤ) (G : SimpleGraph V) (x : V) : ℤ := k - (G.degree x : ℤ)
/-- Off the diagonal, the unused capacity is two less the adjacency indicator and codegree. -/
def s (G : SimpleGraph V) (x y : V) : ℤ :=
  (if x = y then (G.degree x : ℤ)-2 else 0) + 2 - c G x y - a G x y
def packed (G : SimpleGraph V) : Prop := ∀ x y, x ≠ y → c G x y + a G x y ≤ 2
def edgeSlack (G : SimpleGraph V) (x : V) : ℤ := ∑ y, a G x y * s G x y

omit [Fintype V] in
theorem a_symm (G : SimpleGraph V) (x y : V) : a G x y = a G y x := by simp only [a,G.adj_comm x y]
omit [Fintype V] in
theorem a_diag (G : SimpleGraph V) (x : V) : a G x x = 0 := by simp [a]
omit [Fintype V] in
theorem a_cases (G : SimpleGraph V) (x y : V) : a G x y = 0 ∨ a G x y = 1 := by
  by_cases h : G.Adj x y <;> simp [a,h]
omit [Fintype V] in
theorem c_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ c G x y := by unfold c; positivity
omit [Fintype V] in
theorem c_symm (G : SimpleGraph V) (x y : V) : c G x y = c G y x := by rw [c,c,Set.inter_comm]
theorem a_sum (G : SimpleGraph V) (x : V) : ∑ y, a G x y = (G.degree x : ℤ) := by
  simp only [a,Finset.sum_boole]
  congr 2
  ext y
  simp

theorem c_eq (G : SimpleGraph V) (x y : V) : c G x y = ∑ z, a G x z * a G y z := by
  have calcTerm (z : V) : a G x z * a G y z =
      (if G.Adj x z ∧ G.Adj y z then 1 else 0 : ℤ) := by
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [a,hx,hy]
  simp_rw [calcTerm]
  rw [Finset.sum_boole]
  have hs : (↑(Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)) : Set V) =
      G.neighborSet x ∩ G.neighborSet y := by ext z; simp
  rw [c,← hs,Set.ncard_coe_finset]

theorem c_diag (G : SimpleGraph V) (x : V) : c G x x = (G.degree x : ℤ) := by
  rw [c_eq,← a_sum]
  apply Finset.sum_congr rfl
  intro y _
  rcases a_cases G x y with h | h <;> simp [h]

theorem s_diag (G : SimpleGraph V) (x : V) : s G x x = 0 := by
  simp [s,c_diag,a_diag]
theorem s_symm (G : SimpleGraph V) (x y : V) : s G x y = s G y x := by
  by_cases h : x=y
  · subst y; rfl
  · simp only [s,if_neg h,if_neg (Ne.symm h),c_symm G x y,a_symm G x y]
theorem s_off (G : SimpleGraph V) {x y : V} (ne : x ≠ y) : s G x y = 2-c G x y-a G x y := by
  simp [s,ne]
theorem s_nonneg {G : SimpleGraph V} (cap : packed G) (x y : V) : 0 ≤ s G x y := by
  by_cases h : x=y
  · subst y; rw [s_diag]
  · rw [s_off G h]
    have := cap x y h
    omega

/-- Sum of all unused capacities in a row, by counting two-step walks. -/
theorem row (k : ℤ) (size : 2*(Fintype.card V : ℤ) = k^2+2) (G : SimpleGraph V) (x : V) :
    ∑ y, s G x y = k*d k G x + ∑ z, a G x z * d k G z := by
  have cc : ∑ y, c G x y = ∑ z, a G x z * (G.degree z : ℤ) := by
    simp_rw [c_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum,← a_sum]
    congr 1
    exact Finset.sum_congr rfl (fun y _ => a_symm G y z)
  simp only [s,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    a_sum,cc,d,mul_sub,← Finset.sum_mul]
  linear_combination size

def linkGraph (G : SimpleGraph V) (x : V) : SimpleGraph V := {
    Adj := fun y z => G.Adj x y ∧ G.Adj x z ∧ G.Adj y z
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.2.2⟩ }

/-- The neighbors not paired into triangles at x have the same parity as its degree. -/
theorem edge_parity (G : SimpleGraph V) (x : V) : ∃ k : ℤ, edgeSlack G x = (G.degree x : ℤ)-2*k := by
  let L := linkGraph G x
  have link (y z : V) : a G x y * (a G x z * a G y z) = a L y z := by
    by_cases hy : G.Adj x y <;> by_cases hz : G.Adj x z <;>
      by_cases h : G.Adj y z <;> simp [a,L,linkGraph,hy,hz,h]
  have count : ∑ y, a G x y * c G x y = 2*(L.edgeFinset.card : ℤ) := by
    have each (y : V) : a G x y * c G x y = (L.degree y : ℤ) := by
      rw [c_eq,Finset.mul_sum]
      exact (Finset.sum_congr rfl (fun z _ => link y z)).trans (a_sum L y)
    calc _ = ∑ y, (L.degree y : ℤ) := Finset.sum_congr rfl (fun y _ => each y)
         _ = _ := by exact_mod_cast L.sum_degrees_eq_twice_card_edges
  have single (y : V) : a G x y * s G x y = a G x y - a G x y * c G x y := by
    by_cases adj : G.Adj x y
    · rw [s_off G adj.ne]; simp [a,adj]; omega
    · simp [a,adj]
  refine ⟨L.edgeFinset.card,?_⟩
  simp only [edgeSlack,single,Finset.sum_sub_distrib,a_sum,count]

theorem edge_bounds {G : SimpleGraph V} (cap : packed G) (x : V) :
    0 ≤ edgeSlack G x ∧ edgeSlack G x ≤ ∑ y, s G x y := by
  constructor
  · exact Finset.sum_nonneg (fun y _ => mul_nonneg (by rcases a_cases G x y with h|h <;> omega) (s_nonneg cap x y))
  · apply Finset.sum_le_sum
    intro y _
    rcases a_cases G x y with h | h <;> simp [h,s_nonneg cap x y]

theorem entry_le_edge {G : SimpleGraph V} (cap : packed G) {x y : V} (adj : G.Adj x y) :
    s G x y ≤ edgeSlack G x := by
  have le := Finset.single_le_sum (f := fun z => a G x z * s G x z)
    (s := Finset.univ) (a := y)
    (fun z _ => mul_nonneg (by rcases a_cases G x z with h|h <;> omega) (s_nonneg cap x z))
    (Finset.mem_univ y)
  simpa only [a,if_pos adj,one_mul,edgeSlack] using le

end
end ConwayPacking

namespace ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

def hit (u z : V) : ℤ := if z = u then 1 else 0
@[simp] theorem hit_sum (u : V) : ∑ z, hit u z = 1 := by simp [hit]
omit [Fintype V] in
@[simp] theorem hit_self (u : V) : hit u u = 1 := by simp [hit]

theorem positive_entry {f : V → ℤ} (pos : 0 < ∑ z, f z) : ∃ z, 0 < f z := by
  by_contra! h
  have := Finset.sum_nonpos (s := Finset.univ) (fun z _ => h z)
  omega

theorem zero_entries {f : V → ℤ} (nonneg : ∀ z, 0 ≤ f z) (total : ∑ z, f z = 0) :
    ∀ z, f z = 0 := by
  intro z
  have h := Finset.single_le_sum (s := Finset.univ) (f := f)
    (fun v _ => nonneg v) (Finset.mem_univ z)
  have := nonneg z
  omega

omit [Fintype V] in
theorem remove_unit {f : V → ℤ} (h : ∀ z, 0 ≤ f z) {u : V} (positive : 0 < f u) :
    ∀ z, 0 ≤ f z - hit u z := by
  intro z
  by_cases eq : z = u
  · subst z; rw [hit_self]; omega
  · simpa [hit,eq] using h z

theorem two_units {f : V → ℤ} (h : ∀ z, 0 ≤ f z) (total : ∑ z, f z = 2) :
    ∃ u v, ∀ z, f z = hit u z + hit v z := by
  obtain ⟨u,hu⟩ := positive_entry (show 0 < ∑ z, f z by omega)
  let g := fun z => f z - hit u z
  have hn : ∀ z, 0 ≤ g z := remove_unit h hu
  have one : ∑ z, g z = 1 := by simp [g,Finset.sum_sub_distrib,total]
  obtain ⟨v,hv⟩ := positive_entry (show 0 < ∑ z, g z by omega)
  have final := zero_entries (remove_unit hn hv)
    (show ∑ z, (g z - hit v z) = 0 by simp [Finset.sum_sub_distrib,one])
  refine ⟨u,v,fun z => ?_⟩
  have zero := final z
  dsimp [g] at zero
  omega

theorem pair_le_total {f : V → ℤ} (h : ∀ z, 0 ≤ f z) {u v : V} (ne : u ≠ v) :
    f u + f v ≤ ∑ z, f z := by
  have sub : ({u,v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun z _ _ => h z)
  simpa [ne] using le

theorem row_split {k : ℤ} (size : 2*(Fintype.card V : ℤ) = k^2+2) {G : SimpleGraph V} {u v : V} (hd : ∀ z, d k G z = hit u z + hit v z) (x : V) :
    ∑ y, s G x y = k*d k G x + a G x u + a G x v := by
  rw [row k size]
  have pieces : ∑ z, a G x z * d k G z = a G x u + a G x v := by
    simp_rw [hd,mul_add]
    simp [hit,Finset.sum_add_distrib,mul_ite]
  rw [pieces]
  ring

theorem slack_le_row {G : SimpleGraph V} (cap : packed G) (x y : V) :
    s G x y ≤ ∑ z, s G x z :=
  Finset.single_le_sum (fun z _ => s_nonneg cap x z) (Finset.mem_univ y)

/-- Concentrating both units at one vertex would require more slack than its neighbors supply. -/
theorem two_endpoints {k : ℤ} (size : 2*(Fintype.card V : ℤ) = k^2+2) {G : SimpleGraph V} (cap : packed G) (nonneg : ∀ z, 0 ≤ d k G z)
    (total : ∑ z, d k G z = 2) :
    ∃ u v : V, u ≠ v ∧ ∀ z, d k G z = hit u z + hit v z := by
  obtain ⟨u,v,parts⟩ := two_units nonneg total
  refine ⟨u,v,?_,parts⟩
  rintro rfl
  have count := row_split size parts
  have du : d k G u = 2 := by simpa using parts u
  have deg : (G.degree u : ℤ) = k-2 := by unfold d at du; omega
  have bound (z : V) : s G u z ≤ a G u z := by
    by_cases eq : z=u
    · subst z; simp [s_diag,a_diag]
    have dz : d k G z=0 := by simpa [hit,eq] using parts z
    by_cases adj : G.Adj u z
    · rw [s_off G (Ne.symm eq)]
      have one : a G u z = 1 := by simp [a,adj]
      have := c_nonneg G u z
      omega
    · have zero : a G u z = 0 := by simp [a,adj]
      have rowz := count z
      rw [a_symm G z u,zero,dz] at rowz
      simp only [mul_zero] at rowz
      have le := slack_le_row cap z u
      rw [s_symm G z u] at le
      omega
  have le := Finset.sum_le_sum (s := Finset.univ) (fun z _ => bound z)
  rw [a_sum,count,du,a_diag,deg] at le
  have dg : (0:ℤ) ≤ G.degree u := by positivity
  omega

theorem regular_edge_zero {k : ℤ} (even : Even k) {G : SimpleGraph V} (cap : packed G) {z x : V} (deg : d k G z = 0)
    (budget : ∑ y, s G z y ≤ 1) (adj : G.Adj z x) : s G z x = 0 := by
  obtain ⟨triangleCount,parity⟩ := edge_parity G z
  obtain ⟨lower,upper⟩ := edge_bounds cap z
  have elem := entry_le_edge cap adj
  have nonneg := s_nonneg cap z x
  unfold d at deg
  obtain ⟨j,hj⟩ := even
  omega

end
end ConwayPacking

namespace ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

/-- When summed, the ordinary row capacities left over after the two endpoint entries. -/
def gap (k : ℤ) (G : SimpleGraph V) (u v z : V) : ℤ :=
  a G u z + a G v z + (s G u v-a G u v)*d k G z - (s G u z+s G v z)

theorem gap_count {k : ℤ} (size : 2*(Fintype.card V : ℤ) = k^2+2) {G : SimpleGraph V} (cap : packed G) {u v : V} (ne : u ≠ v)
    (parts : ∀ z, d k G z = hit u z + hit v z) (total : ∑ z, d k G z = 2) :
    (∀ z, 0 ≤ gap k G u v z) ∧ ∑ z, gap k G u v z = 2*s G u v-4*a G u v-2 := by
  have du : d k G u = 1 := by simpa [hit,ne] using parts u
  have dv : d k G v = 1 := by simpa [hit,Ne.symm ne] using parts v
  constructor
  · intro z
    by_cases zu : z=u
    · subst z
      simp only [gap,a_diag,s_diag,du,mul_one,a_symm G v u,s_symm G v u]
      ring_nf
      rfl
    by_cases zv : z=v
    · subst z
      simp only [gap,a_diag,s_diag,dv,mul_one]
      ring_nf
      rfl
    have dz : d k G z=0 := by simpa [hit,zu,zv] using parts z
    have le := pair_le_total (fun w => s_nonneg cap z w) ne
    rw [row_split size parts,dz,s_symm G z u,s_symm G z v,a_symm G z u,a_symm G z v] at le
    simp only [mul_zero] at le
    unfold gap
    rw [dz,mul_zero]
    omega
  · have ru := row_split size parts u
    have rv := row_split size parts v
    rw [du,a_diag] at ru
    rw [dv,a_diag,a_symm G v u] at rv
    simp only [gap,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      total,a_sum,ru,rv]
    unfold d at du dv
    simp only [mul_one] at *
    omega

/-- An odd-degree endpoint has an incident edge outside all triangles. Parity at its other
endpoint forces this vertex to neighbor the second deficient vertex as well. -/
theorem common_lower {k : ℤ} (even : Even k) (size : 2*(Fintype.card V : ℤ) = k^2+2) {G : SimpleGraph V} (cap : packed G) {u v : V} (ne : u ≠ v)
    (parts : ∀ z, d k G z = hit u z + hit v z) (nonadj : ¬G.Adj u v) :
    1 ≤ c G u v := by
  have du : d k G u=1 := by simpa [hit,ne] using parts u
  have degu : (G.degree u : ℤ) = k-1 := by unfold d at du; omega
  obtain ⟨triangleCount,parity⟩ := edge_parity G u
  obtain ⟨j,hj⟩ := even
  have even : Even k := ⟨j,hj⟩
  have bnd := (edge_bounds cap u).1
  obtain ⟨z,pos⟩ := positive_entry (f := fun z => a G u z*s G u z)
    (show 0 < edgeSlack G u by omega)
  have uz : G.Adj u z := by
    by_contra no
    simp [a,no] at pos
  have zu : z ≠ u := Ne.symm uz.ne
  have zv : z ≠ v := fun h => nonadj (h ▸ uz)
  have dz : d k G z=0 := by simpa [hit,zu,zv] using parts z
  have vz : G.Adj v z := by
    by_contra no
    have budget := row_split size parts z
    rw [a_symm G z u,a_symm G z v,dz] at budget
    have au : a G u z=1 := by simp [a,uz]
    have av : a G v z=0 := by simp [a,no]
    rw [au,av] at budget
    simp only [mul_zero] at budget
    have er := regular_edge_zero even cap dz (by omega) uz.symm
    rw [s_symm G z u] at er
    rw [er,mul_zero] at pos
    omega
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun t => a G u t*a G v t)
    (fun t _ => mul_nonneg (by rcases a_cases G u t with h|h <;> omega)
      (by rcases a_cases G v t with h|h <;> omega))
    (Finset.mem_univ z)
  rw [← c_eq] at h
  simpa [a,uz,vz] using h

theorem neighbor_room {k : ℤ} (even : Even k) (size : 2*(Fintype.card V : ℤ) = k^2+2) {G : SimpleGraph V} (cap : packed G) {u v z : V}
    (parts : ∀ t, d k G t = hit u t + hit v t) (nonadj : ¬G.Adj u v) (uz : G.Adj u z)
    (balance : s G u z+s G v z = a G u z+a G v z) :
    (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1 := by
  have zu : z ≠ u := Ne.symm uz.ne
  have zv : z ≠ v := fun h => nonadj (h ▸ uz)
  have dz : d k G z=0 := by simpa [hit,zu,zv] using parts z
  have au : a G u z=1 := by simp [a,uz]
  rw [au] at balance
  have su := s_off G uz.ne
  have sv := s_off G (Ne.symm zv)
  have cu := c_nonneg G u z
  have cv := c_nonneg G v z
  rw [au] at su
  by_cases vz : G.Adj v z
  · have av : a G v z=1 := by simp [a,vz]
    rw [av] at balance sv
    rw [if_pos vz]
    unfold c at sv cv
    omega
  · have av : a G v z=0 := by simp [a,vz]
    rw [av] at balance sv
    have budget := row_split size parts z
    rw [a_symm G z u,a_symm G z v,dz,au,av] at budget
    simp only [mul_zero] at budget
    have er := regular_edge_zero even cap dz (by omega) uz.symm
    rw [s_symm G z u] at er
    rw [if_neg vz]
    unfold c at sv cv
    omega

/-- One-edge completion for even degree k and 2|V| = k²+2, with the local
common-neighbor bounds λ=1 and μ=2. -/
theorem complete (k : ℤ) (even : Even k) (size : 2*(Fintype.card V : ℤ) = k^2+2) (G : SimpleGraph V) (cap : packed G) (nonneg : ∀ z, 0 ≤ d k G z)
    (total : ∑ z, d k G z = 2) :
    ∃ u v : V, u ≠ v ∧ ¬G.Adj u v ∧ (∀ z, d k G z = hit u z + hit v z) ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard = 1 ∧
      (∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1) := by
  obtain ⟨u,v,ne,parts⟩ := two_endpoints size cap nonneg total
  obtain ⟨gapNonneg,gapSum⟩ := gap_count size cap ne parts total
  have sumNonneg := Finset.sum_nonneg (s := Finset.univ) (f := gap k G u v) (fun z _ => gapNonneg z)
  have suv := s_off G ne
  have cn := c_nonneg G u v
  have nonadj : ¬G.Adj u v := by
    intro adjacent
    have auv : a G u v=1 := by simp [a,adjacent]
    omega
  have auv : a G u v=0 := by simp [a,nonadj]
  have lb := common_lower even size cap ne parts nonadj
  have one : c G u v=1 := by omega
  have tight := zero_entries gapNonneg (show ∑ z, gap k G u v z=0 by omega)
  have balance (z : V) (zu : z ≠ u) (zv : z ≠ v) :
      s G u z+s G v z=a G u z+a G v z := by
    have dz : d k G z=0 := by simpa [hit,zu,zv] using parts z
    have h := tight z
    unfold gap at h
    rw [dz,mul_zero] at h
    omega
  refine ⟨u,v,ne,nonadj,parts,?_,?_,?_⟩
  · unfold c at one
    omega
  · intro z uz
    have h : G.Adj u z := uz
    exact neighbor_room even size cap parts nonadj h (balance z (Ne.symm h.ne) (fun e => nonadj (e ▸ h)))
  · intro z vz
    have h : G.Adj v z := vz
    have notvu : ¬G.Adj v u := fun vu => nonadj vu.symm
    have b := balance z (fun e => notvu (e ▸ h)) (Ne.symm h.ne)
    exact neighbor_room even size cap (fun t => (parts t).trans (add_comm _ _)) notvu h (by omega)

end
end ConwayPacking

namespace ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem supported_sum (P : Finset V) (f : V → ℤ) (outside : ∀ x ∉ P, f x=0) :
    ∑ x ∈ P, f x = ∑ x, f x :=
  Finset.sum_subset (Finset.subset_univ P) (fun x _ out => outside x out)

theorem split_square (P : Finset V) (f : V → V → ℤ) (sym : ∀ x y, f x y=f y x) :
    (∑ x, ∑ y, f x y) + (∑ x ∈ P, ∑ y ∈ P, f x y) - 2*(∑ x ∈ P, ∑ y, f x y) =
      ∑ x ∈ Pᶜ, ∑ y ∈ Pᶜ, f x y := by
  have split (Q : Finset V) : (∑ x ∈ Q, ∑ y ∈ P, f x y) + (∑ x ∈ Q, ∑ y ∈ Pᶜ, f x y)
      = ∑ x ∈ Q, ∑ y, f x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_add_sum_compl P _)
  have cross : (∑ x ∈ Pᶜ, ∑ y ∈ P, f x y) = ∑ x ∈ P, ∑ y ∈ Pᶜ, f x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => sym y x))
  have h := Finset.sum_add_sum_compl P (fun x => ∑ y, f x y)
  linarith [split P,split Pᶜ]

/-- The total slack within the deficient vertices equals the squared deficits,
twice their weighted internal degrees, and the slack on the ordinary vertices. -/
theorem internal_balance (k : ℤ) (size : 2*(Fintype.card V : ℤ) = k^2+2)
    (G : SimpleGraph V) (P : Finset V) (supp : ∀ z ∉ P, d k G z=0) :
    (∑ x ∈ P, ∑ y ∈ P, s G x y) = (∑ x ∈ P, (d k G x)^2) +
      2*(∑ x ∈ P, d k G x*(∑ y ∈ P, a G x y)) + ∑ x ∈ Pᶜ, ∑ y ∈ Pᶜ, s G x y := by
  let F := fun x => d k G x
  have out : ∀ z ∉ P,F z=0 := supp
  have column (z : V) : ∑ x, a G x z = (G.degree z : ℤ) := by
    rw [← a_sum G z]
    exact Finset.sum_congr rfl (fun x _ => a_symm G x z)
  have inrow : (∑ x ∈ P, ∑ y, s G x y) =
      k*(∑ x ∈ P,F x) + ∑ z ∈ P, F z*(∑ x ∈ P,a G z x) := by
    simp_rw [row k size]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm,← supported_sum P (fun z => ∑ x ∈ P,a G x z * d k G z)
      (fun z hz => by simp [supp z hz])]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [a_symm G x z,mul_comm])
  have allrow : (∑ x, ∑ y, s G x y) = 2*k*(∑ x ∈ P,F x) - ∑ z ∈ P,(F z)^2 := by
    simp_rw [row k size]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
    simp_rw [← Finset.sum_mul,column]
    have term (z : V) : (G.degree z : ℤ)*d k G z = k*F z-(F z)^2 := by
      dsimp [F,d]
      ring
    simp_rw [term]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← supported_sum P F out]
    rw [← supported_sum P (fun x => F x^2) (fun z hz => by simp [out z hz])]
    ring
  have eq := split_square P (s G) (s_symm G)
  rw [allrow,inrow] at eq
  change (∑ x ∈ P, ∑ y ∈ P, s G x y) = (∑ x ∈ P,F x^2) + _ + _
  linear_combination eq

end
end ConwayPacking

namespace ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def T (k : ℤ) (G : SimpleGraph V) (i j : V) : ℤ :=
  s G i j + (if i=j then d k G i else 0)

theorem T_eq (k : ℤ) (G : SimpleGraph V) (i j : V) :
    T k G i j = 2 + (if i=j then k-2 else 0) - a G i j - c G i j := by
  by_cases h : i=j
  · subst j
    simp [T,s,d]
    ring
  · simp [T,s,h]
    ring

omit [DecidableEq V] in
theorem ac_comm (G : SimpleGraph V) (i j : V) :
    ∑ z, a G i z*c G z j = ∑ z, c G i z*a G z j := by
  simp_rw [c_eq,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro h _
  rw [a_symm G h z,a_symm G j z]
  ring

theorem commutator (k : ℤ) (G : SimpleGraph V) (i j : V) :
    (∑ h, a G i h*T k G h j) - (∑ h, T k G i h*a G h j) = 2*(d k G j-d k G i) := by
  have col : ∑ h, a G h j=(G.degree j : ℤ) := by
    rw [← a_sum G j]
    exact Finset.sum_congr rfl (fun h _ => a_symm G h j)
  simp_rw [T_eq,mul_sub,sub_mul,mul_add,add_mul]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,a_sum,col,ac_comm,d]
  ring

omit [DecidableEq V] in
theorem positive_unit {f : V → ℤ} (h : ∀ z, 0 ≤ f z) (one : ∑ z, f z = 1) :
    ∃ w, ∀ z, f z = hit w z := by
  obtain ⟨w,hw⟩ := positive_entry (show 0 < ∑ z, f z by omega)
  have zeros := zero_entries (remove_unit h hw)
    (show ∑ z, (f z-hit w z)=0 by simp [Finset.sum_sub_distrib,one])
  exact ⟨w, fun z => by have := zeros z; omega⟩

theorem common_finset (G : SimpleGraph V) (x y : V) :
    ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) = c G x y := by
  unfold c
  have eq : (↑(G.neighborFinset x ∩ G.neighborFinset y) : Set V) =
      G.neighborSet x ∩ G.neighborSet y := by ext z; simp
  rw [← eq,Set.ncard_coe_finset]

def pureNeighbors (G : SimpleGraph V) (P : Finset V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (fun i => i ∉ P ∧ ∀ y ∈ P, y ≠ x → ¬ G.Adj y i)

theorem pure_iff {G : SimpleGraph V} {P : Finset V} {x i : V} :
    i ∈ pureNeighbors G P x ↔ G.Adj x i ∧ i ∉ P ∧ ∀ y ∈ P, y ≠ x → ¬G.Adj y i := by
  simp [pureNeighbors]

theorem pure_lower {G : SimpleGraph V} (cap : packed G) (P : Finset V) {x : V} (hx : x∈P) :
    (G.degree x : ℤ) ≤ (pureNeighbors G P x).card + 2*((P.card : ℤ)-1) := by
  let forbidden (y : V) := (G.neighborFinset x ∩ G.neighborFinset y) ∪
    (if G.Adj x y then {y} else ∅)
  have small (y : V) (hy : y∈P.erase x) : (forbidden y).card ≤ 2 := by
    have ne := Finset.ne_of_mem_erase hy
    have lim := cap x y (Ne.symm ne)
    have both := common_finset G x y
    have bound := Finset.card_union_le (G.neighborFinset x ∩ G.neighborFinset y)
      (if G.Adj x y then {y} else ∅)
    change (forbidden y).card ≤ _ at bound
    by_cases adj : G.Adj x y
    · simp only [if_pos adj,Finset.card_singleton] at bound
      have av : a G x y=1 := by simp [a,adj]
      omega
    · simp only [if_neg adj,Finset.card_empty] at bound
      have av : a G x y=0 := by simp [a,adj]
      omega
  have subset : G.neighborFinset x ⊆ pureNeighbors G P x ∪ (P.erase x).biUnion forbidden := by
    intro i hi
    have xi : G.Adj x i := (G.mem_neighborFinset x i).mp hi
    by_cases pi : i ∈ P
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_erase.mpr ⟨Ne.symm xi.ne,pi⟩, by simp [forbidden,xi]⟩
    by_cases pu : ∀ y∈P, y≠x → ¬G.Adj y i
    · exact Finset.mem_union_left _ (pure_iff.mpr ⟨xi,pi,pu⟩)
    push Not at pu
    obtain ⟨y,py,ne,yi⟩ := pu
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨y,Finset.mem_erase.mpr ⟨ne,py⟩,?_⟩
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,(G.mem_neighborFinset y i).mpr yi⟩)
  have cover := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have uq := Finset.card_biUnion_le (s := P.erase x) (t := forbidden)
  have upper := Finset.sum_le_sum small
  simp only [Finset.sum_const,smul_eq_mul] at upper
  rw [G.card_neighborFinset_eq_degree] at cover
  have erase := Finset.card_erase_add_one hx
  omega

end
end ConwayPacking

/-! The vertices of positive deficit form D. Every other vertex has degree 14. -/

namespace Conway691
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
abbrev V := Fin 99
structure Model where
  G : SimpleGraph V
  cap : packed G
  nonneg : ∀ z, 0 ≤ d 14 G z
  total : ∑ z, d 14 G z = 4

namespace Model
variable (M : Model)
abbrev δ := d 14 M.G
abbrev A := a M.G
abbrev S := s M.G
abbrev C := c M.G
def D : Finset V := Finset.univ.filter (fun x => 0 < M.δ x)
def O : Finset V := M.Dᶜ
def pure (x : V) := pureNeighbors M.G M.D x

theorem mark {x : V} : x∈M.D ↔ 0<M.δ x := by simp [D]
theorem ordinary {x : V} : x∈M.O ↔ M.δ x=0 := by
  have hn : 0 ≤ M.δ x := M.nonneg x
  simp only [O,Finset.mem_compl,M.mark]
  omega
theorem outside (x : V) (hx : x∉M.D) : M.δ x=0 :=
  M.ordinary.mp (Finset.mem_compl.mpr hx)
theorem sum_def : ∑ x∈M.D, M.δ x=4 := (supported_sum M.D _ M.outside).trans M.total
theorem row_budget (x : V) : ∑ y, M.S x y=14*M.δ x+∑ z∈M.D,M.A x z*M.δ z := by
  rw [row 14 (by norm_num)]
  rw [supported_sum M.D _ (fun z hz => by rw [M.outside z hz,mul_zero])]
theorem sum_neighbors (x : V) : ∑ z, M.A x z = 14-M.δ x := by rw [a_sum]; unfold δ d; ring
theorem unmarked_budget {z : V} (hz : z∈M.O) : ∑ y,M.S z y ≤ 4 := by
  rw [M.row_budget,M.ordinary.mp hz,mul_zero,zero_add,← M.sum_def]
  apply Finset.sum_le_sum
  intro x _
  rcases a_cases M.G z x with h|h <;> change _ = _ at h <;> rw [show M.A z x = _ from h] <;> simp [M.nonneg x]
theorem split_O_D (f : V → ℤ) : (∑ z∈M.O,f z)+(∑ z∈M.D,f z)=∑ z,f z := by
  rw [add_comm]; exact Finset.sum_add_sum_compl M.D f

theorem inner_identity :
    (∑ x∈M.D,∑ y∈M.D,M.S x y) = (∑ x∈M.D,M.δ x^2) +
      2*(∑ x∈M.D,M.δ x*(∑ y∈M.D,M.A x y)) + ∑ x∈M.O,∑ y∈M.O,M.S x y := by
  exact internal_balance (V := V) 14 (by norm_num [V]) M.G M.D M.outside
theorem inner_nonneg : 0 ≤ ∑ x∈M.D,M.δ x*(∑ y∈M.D,M.A x y) := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (M.nonneg x) (Finset.sum_nonneg (fun y _ => by rcases a_cases M.G x y with h|h <;> change 0 ≤ a M.G x y <;> omega))
theorem residual_nonneg : 0 ≤ ∑ x∈M.O,∑ y∈M.O,M.S x y :=
  Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => s_nonneg M.cap x y))

theorem inner_row_le {x : V} (hx : x∈M.D) :
    ∑ y∈M.D,M.S x y ≤ 2*((M.D.card : ℤ)-1) := by
  have bound : ∑ y∈M.D.erase x,M.S x y ≤ ∑ _y∈M.D.erase x,(2:ℤ) := by
    apply Finset.sum_le_sum
    intro y hy
    have off := s_off M.G (Ne.symm (Finset.ne_of_mem_erase hy))
    have cp := c_nonneg M.G x y
    rcases a_cases M.G x y with h|h <;> change s M.G x y ≤ 2 <;> omega
  have erase := Finset.sum_erase_add M.D (fun y => M.S x y) hx
  rw [show M.S x x = 0 from s_diag M.G x,add_zero] at erase
  have card := Finset.card_erase_add_one hx
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  omega

theorem support_size : M.D.card=3 ∨ M.D.card=4 := by
  have series := M.sum_def
  have one : ∑ _x∈M.D,(1:ℤ) ≤ ∑ x∈M.D,M.δ x :=
    Finset.sum_le_sum (fun x hx => by have := M.mark.mp hx; omega)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at one
  have quadratic : ∑ x∈M.D,(2*M.δ x-1) ≤ ∑ x∈M.D,M.δ x^2 :=
    Finset.sum_le_sum (fun x _ => by nlinarith [sq_nonneg (M.δ x-1)])
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one,series] at quadratic
  have upper := Finset.sum_le_sum (s := M.D) (fun x hx => M.inner_row_le hx)
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have inside := M.inner_identity
  have pos := M.inner_nonneg
  have rem := M.residual_nonneg
  by_contra! bad
  have small : M.D.card ≤ 2 := by omega
  interval_cases n : M.D.card <;> norm_num [n] at quadratic upper <;> omega

theorem outside_leaf_min {x : V} (leaf : M.δ x=1) :
    8 ≤ ∑ z∈M.O,M.S x z := by
  have hx : x∈M.D := M.mark.mpr (by omega)
  have outside := M.split_O_D (M.S x)
  have inside := M.inner_row_le hx
  have total := M.row_budget x
  have pos : 0 ≤ ∑ z∈M.D, M.A x z*M.δ z := by
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (by rcases a_cases M.G x z with h|h <;> change 0 ≤ a M.G x z <;> omega) (M.nonneg z)
  rcases M.support_size with n|n <;> omega

theorem pure_min {x : V} (leaf : M.δ x=1) :
    (M.pure x).card + 2*(M.D.card-1) ≥ 13 := by
  have hx : x∈M.D := M.mark.mpr (by omega)
  have h := pure_lower M.cap M.D hx
  have hd : (M.G.degree x : ℤ)=13 := by unfold δ d at leaf; omega
  change _ ≤ ((M.pure x).card : ℤ) + _ at h
  have hn := M.support_size
  omega

end Model
end
end Conway691

/-! Each ordinary vertex adjacent to just one marked leaf has exactly one unit of unused capacity. All such vertices at a given leaf use this unit at the same marked partner. -/

namespace Conway691.Model
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem anonneg (x y : V) : 0 ≤ M.A x y := by
  rcases a_cases M.G x y with h|h <;> change 0 ≤ a M.G x y <;> omega
theorem ale (x y : V) : M.A x y ≤ 1 := by
  rcases a_cases M.G x y with h|h <;> change a M.G x y ≤ 1 <;> omega
theorem sne (x y : V) : 0 ≤ M.S x y := s_nonneg M.cap x y
theorem cap2 {x y : V} (ne : x≠y) : M.C x y ≤ 2 := by
  have ha := M.cap x y ne
  have hn := M.anonneg x y
  change M.C x y + M.A x y ≤ 2 at ha
  omega

theorem pure_char {x i : V} (hi : i∈M.pure x) :
    M.G.Adj x i ∧ i∈M.O ∧ ∀ z∈M.D, M.A i z = hit x z := by
  obtain ⟨xi,outside,rest⟩ := pure_iff.mp hi
  refine ⟨xi,Finset.mem_compl.mpr outside,?_⟩
  intro z hz
  by_cases same : z=x
  · subst z; simp [A,a,hit,xi.symm]
  · have no : ¬M.G.Adj i z := fun h => rest z hz same h.symm
    simp [A,a,hit,no,same]

def signal (x i w : V) : Prop := i∈M.pure x ∧ ∀ z, M.S i z=hit w z

theorem pure_signal {x i : V} (leaf : M.δ x=1) (hi : i∈M.pure x) : ∃ w, M.signal x i w := by
  obtain ⟨_,ordinary,only⟩ := M.pure_char hi
  have hx : x∈M.D := M.mark.mpr (by omega)
  have row := M.row_budget i
  rw [M.ordinary.mp ordinary,mul_zero,zero_add] at row
  have eq : (∑ z∈M.D, M.A i z*M.δ z) = M.δ x := by
    calc _ = ∑ z∈M.D,hit x z*M.δ z := Finset.sum_congr rfl (fun z hz => by rw [only z hz])
         _ = _ := by simp [hit,ite_mul,hx]
  obtain ⟨w,slots⟩ := positive_unit (M.sne i) (row.trans (eq.trans leaf))
  exact ⟨w,hi,slots⟩

theorem signal_eq {x i w : V} (hx : x∈M.D) (sig : M.signal x i w) (j : V) :
    T 14 M.G x j + (∑ h∈M.O, M.A i h*M.S h j) = M.A w j+2*M.δ j := by
  obtain ⟨_,oi,only⟩ := M.pure_char sig.1
  have di := M.ordinary.mp oi
  have eq := commutator 14 M.G i j
  change (∑ h, M.A i h*T 14 M.G h j)-(∑ h, T 14 M.G i h*M.A h j)=2*(M.δ j-M.δ i) at eq
  have val (y j : V) (oy : y∈M.O) : T 14 M.G y j=M.S y j := by
    have h := M.ordinary.mp oy
    change M.S y j + (if y=j then M.δ y else 0) = M.S y j
    simp [h]
  have rs : (∑ h,T 14 M.G i h*M.A h j) = M.A w j := by
    simp_rw [val i _ oi,sig.2]
    simp [hit,ite_mul]
  have inner : (∑ h∈M.D,M.A i h*T 14 M.G h j) = T 14 M.G x j := by
    calc _ = ∑ h∈M.D, hit x h*T 14 M.G h j := Finset.sum_congr rfl (fun h hh => by rw [only h hh])
         _ = _ := by simp [hit,ite_mul,hx]
  have outer : (∑ h∈M.O,M.A i h*T 14 M.G h j) = ∑ h∈M.O,M.A i h*M.S h j :=
    Finset.sum_congr rfl (fun h hh => by rw [val h j hh])
  rw [rs,di,← M.split_O_D (fun h => M.A i h*T 14 M.G h j),inner,outer] at eq
  omega

theorem signal_ordinary {x i w z : V} (hx : x∈M.D) (sig : M.signal x i w) (oz : z∈M.O) :
    M.S x z + (∑ h∈M.O,M.A i h*M.S h z) = M.A w z := by
  have eq := M.signal_eq hx sig z
  have ne : x≠z := fun e => (Finset.mem_compl.mp oz) (e ▸ hx)
  have val : T 14 M.G x z = M.S x z := by simp [T,ne,S]
  rw [val,M.ordinary.mp oz,mul_zero,add_zero] at eq
  exact eq

theorem signal_bound {x i w z : V} (hx : x∈M.D) (sig : M.signal x i w) (oz : z∈M.O) :
    M.S x z ≤ M.A w z := by
  have e := M.signal_ordinary hx sig oz
  have nonneg : 0 ≤ ∑ h∈M.O,M.A i h*M.S h z :=
    Finset.sum_nonneg (fun h _ => mul_nonneg (M.anonneg i h) (M.sne h z))
  omega

theorem common_bound {u v : V} (f : V → ℤ) (hu : ∀ z∈M.O, f z ≤ M.A u z)
    (hv : ∀ z∈M.O, f z ≤ M.A v z) : ∑ z∈M.O,f z ≤ M.C u v := by
  have bounds : ∑ z∈M.O,f z ≤ ∑ z∈M.O,M.A u z*M.A v z := by
    apply Finset.sum_le_sum
    intro z oz
    have h1 := hu z oz
    have h2 := hv z oz
    rcases a_cases M.G u z with hu|hu <;> rcases a_cases M.G v z with hv|hv <;>
      change _ ≤ a M.G u z*a M.G v z <;> change f z ≤ a M.G u z at h1 <;>
      change f z ≤ a M.G v z at h2 <;> rw [hu,hv] <;> omega
  exact bounds.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M.O)
    (fun z _ _ => mul_nonneg (M.anonneg u z) (M.anonneg v z))).trans_eq (c_eq M.G u v).symm)

theorem unique_signal {x i j u v : V} (leaf : M.δ x=1)
    (iu : M.signal x i u) (jv : M.signal x j v) : u=v := by
  by_contra ne
  have hx := M.mark.mpr (show 0<M.δ x by omega)
  have count := M.common_bound (M.S x) (fun _ hz => M.signal_bound hx iu hz)
    (fun _ hz => M.signal_bound hx jv hz)
  have lower := M.outside_leaf_min leaf
  have upper := M.cap2 ne
  omega

theorem pure_seven {x : V} (leaf : M.δ x=1) : 7 ≤ (M.pure x).card := by
  have h := M.pure_min leaf
  have n := M.support_size
  omega

theorem partner_exists {x : V} (leaf : M.δ x=1) :
    ∃ w∈M.D, w≠x ∧ ∀ i∈M.pure x, M.signal x i w := by
  have seven := M.pure_seven leaf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(M.pure x).card by omega)
  obtain ⟨w,iw⟩ := M.pure_signal leaf hi
  have all (j : V) (hj : j∈M.pure x) : M.signal x j w := by
    obtain ⟨v,jv⟩ := M.pure_signal leaf hj
    exact M.unique_signal leaf jv iw ▸ jv
  have markW : w∈M.D := by
    by_contra ordinary
    have bound := M.unmarked_budget (Finset.mem_compl.mpr ordinary)
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := M.S w) (Finset.subset_univ (M.pure x))
      (fun z _ _ => M.sne w z)
    have yes (j : V) (hj : j∈M.pure x) : M.S w j=1 := by
      rw [show M.S w j=M.S j w from s_symm M.G w j,(all j hj).2,hit_self]
    have num : (∑ j∈M.pure x,M.S w j)=((M.pure x).card:ℤ) := by
      rw [Finset.sum_congr rfl yes]
      simp
    omega
  have different : w≠x := by
    rintro rfl
    obtain ⟨adj,oi,_⟩ := M.pure_char hi
    have hsum : ∑ z,M.S i z=1 := by simp_rw [iw.2]; simp
    have zero := regular_edge_zero (show Even (14:ℤ) by decide) M.cap (M.ordinary.mp oi) hsum.le adj.symm
    have unit := iw.2 w
    rw [hit_self] at unit
    change M.S i w=0 at zero
    omega
  exact ⟨w,markW,different,all⟩

end
end Conway691.Model

/-! Counting the pure neighbors forces every leaf to use the full capacity offered by its partner at ordinary vertices. -/

namespace Conway691.Model
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

def mate (x : V) : V := if h : M.δ x=1 then Classical.choose (M.partner_exists h) else x

theorem mate_spec {x : V} (leaf : M.δ x=1) :
    M.mate x∈M.D ∧ M.mate x≠x ∧ ∀ i∈M.pure x, M.signal x i (M.mate x) := by
  simpa only [mate,dif_pos leaf] using (Classical.choose_spec (M.partner_exists leaf))

theorem mate_bound {x z : V} (leaf : M.δ x=1) (oz : z∈M.O) :
    M.S x z ≤ M.A (M.mate x) z := by
  have seven := M.pure_seven leaf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(M.pure x).card by omega)
  exact M.signal_bound (M.mark.mpr (by omega)) ((M.mate_spec leaf).2.2 i hi) oz

theorem pure_subset {x : V} : M.pure x ⊆ M.O := fun _ hi => (M.pure_char hi).2.1

theorem mate_reciprocal {x : V} (leaf : M.δ x=1) (leafW : M.δ (M.mate x)=1) :
    M.mate (M.mate x)=x := by
  let w := M.mate x
  change M.mate w=x
  have wleaf : M.δ w=1 := leafW
  by_contra ne
  have nb (z : V) (hz : z∈M.O) :
      M.S x z + (if z∈M.pure w then 1 else 0) ≤ M.A w z := by
    by_cases pure : z∈M.pure w
    · have ad := (M.pure_char pure).1
      have sep := ((M.mate_spec wleaf).2.2 z pure).2 x
      have sym : M.S x z=M.S z x := s_symm M.G x z
      have ax : M.A w z=1 := by simp [A,a,ad]
      simp only [hit,if_neg (Ne.symm ne)] at sep
      rw [if_pos pure,ax]
      omega
    · rw [if_neg pure,add_zero]
      exact M.mate_bound leaf hz
  have count := Finset.sum_le_sum nb
  have filter : M.O.filter (fun z => z∈M.pure w) = M.pure w := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hz => ⟨M.pure_subset hz,hz⟩⟩
  have nsum : ∑ z∈M.O,(if z∈M.pure w then (1:ℤ) else 0) = (M.pure w).card := by
    rw [Finset.sum_boole,filter]
  rw [Finset.sum_add_distrib,nsum] at count
  have full := Finset.sum_le_sum_of_subset_of_nonneg (f := M.A w) (Finset.subset_univ M.O)
    (fun z _ _ => M.anonneg w z)
  have seven := M.pure_seven wleaf
  have eight := M.outside_leaf_min leaf
  rw [M.sum_neighbors,wleaf] at full
  omega

theorem signal_cover {x z : V} (leaf : M.δ x=1) (oz : z∈M.O) :
    ((M.pure x).card : ℤ)*(M.A (M.mate x) z-M.S x z) ≤ 2*(∑ h∈M.O,M.S h z) := by
  have hx := M.mark.mpr (show 0<M.δ x by omega)
  have each (i : V) (pi : i∈M.pure x) :
      M.A (M.mate x) z-M.S x z=∑ h∈M.O,M.A i h*M.S h z := by
    have eq := M.signal_ordinary hx ((M.mate_spec leaf).2.2 i pi) oz
    omega
  have degreeBound (h : V) (oh : h∈M.O) : ∑ i∈M.pure x,M.A i h ≤ 2 := by
    have goal (i : V) (pi : i∈M.pure x) : M.A i h=M.A x i*M.A h i := by
      have adj := (M.pure_char pi).1
      have one : M.A x i=1 := by simp [A,a,adj]
      rw [one,one_mul]; exact a_symm M.G i h
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => M.A x i*M.A h i)
      (Finset.subset_univ (M.pure x)) (fun i _ _ => mul_nonneg (M.anonneg x i) (M.anonneg h i))
    have lim := M.cap2 (show x≠h from fun e => (Finset.mem_compl.mp oh) (e ▸ hx))
    rw [Finset.sum_congr rfl goal]
    exact sub.trans ((c_eq M.G x h).ge.trans lim)
  calc _ = ∑ _i∈M.pure x, (M.A (M.mate x) z-M.S x z) := by simp [mul_sub]
       _ = ∑ i∈M.pure x,∑ h∈M.O,M.A i h*M.S h z := Finset.sum_congr rfl each
       _ = ∑ h∈M.O,(∑ i∈M.pure x,M.A i h)*M.S h z := by
         rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
       _ ≤ ∑ h∈M.O,2*M.S h z := Finset.sum_le_sum (fun h hh =>
         mul_le_mul_of_nonneg_right (degreeBound h hh) (M.sne h z))
       _ = _ := (Finset.mul_sum _ _ _).symm

theorem residual_le_row {z : V} : (∑ h∈M.O,M.S h z) ≤ ∑ h,M.S z h := by
  have eq : ∑ h∈M.O,M.S h z = ∑ h∈M.O,M.S z h :=
    Finset.sum_congr rfl (fun h _ => s_symm M.G h z)
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M.O) (fun h _ _ => M.sne z h)

theorem exact_if_budget {x z : V} (leaf : M.δ x=1) (oz : z∈M.O)
    (bound : 2*(∑ h∈M.O,M.S h z) < (M.pure x).card) : M.S x z=M.A (M.mate x) z := by
  have upper := M.mate_bound leaf oz
  by_contra ne
  have gap : 1≤M.A (M.mate x) z-M.S x z := by omega
  have lower := mul_le_mul_of_nonneg_left gap (show 0 ≤ ((M.pure x).card : ℤ) by positivity)
  have cover := M.signal_cover leaf oz
  rw [mul_one] at lower
  omega

theorem three_leaf_exact {x z : V} (three : M.D.card=3) (leaf : M.δ x=1) (oz : z∈M.O) :
    M.S x z=M.A (M.mate x) z := by
  apply M.exact_if_budget leaf oz
  have lower := M.pure_min leaf
  have residual := M.residual_le_row (z := z)
  have budget := M.unmarked_budget oz
  omega

end
end Conway691.Model

/-! For four marked vertices, an ordinary vertex adjacent to all four has zero residual capacity at other ordinary vertices. The remaining ordinary vertices have at most three units. -/

namespace Conway691.Model
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem four_leaf (four : M.D.card=4) {x : V} (hx : x∈M.D) : M.δ x=1 := by
  have lower (z : V) : 0≤M.δ z-(if z∈M.D then 1 else 0) := by
    by_cases hz : z∈M.D
    · rw [if_pos hz]; have := M.mark.mp hz; omega
    · rw [if_neg hz,sub_zero]; exact M.nonneg z
  have sum : ∑ z, (M.δ z-(if z∈M.D then 1 else 0))=0 := by
    rw [Finset.sum_sub_distrib,M.total,Finset.sum_boole]
    simp [four]
  have e := zero_entries lower sum x
  rw [if_pos hx] at e
  omega

def markedNeighbors (z : V) : Finset V := M.D.filter (M.G.Adj z)

theorem marked_count (z : V) : ∑ x∈M.D,M.A z x=((M.markedNeighbors z).card : ℤ) := by
  simp [A,a,Finset.sum_boole,markedNeighbors]

theorem four_budget (four : M.D.card=4) {z : V} (oz : z∈M.O) :
    (∑ h,M.S z h)=((M.markedNeighbors z).card : ℤ) := by
  rw [M.row_budget,M.ordinary.mp oz,mul_zero,zero_add,← M.marked_count]
  exact Finset.sum_congr rfl (fun h hh => by rw [M.four_leaf four hh,mul_one])

theorem small_marked_zero (four : M.D.card=4) {h z : V} (oh : h∈M.O) (oz : z∈M.O)
    (small : (M.markedNeighbors h).card≤1) : M.S h z=0 := by
  by_cases empty : (M.markedNeighbors h).card=0
  · have b := M.four_budget four oh
    have le := slack_le_row M.cap h z
    have n := M.sne h z
    change M.S h z≤∑ t,M.S h t at le
    omega
  · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (M.markedNeighbors h).card=1 by omega)
    have sy : y∈M.markedNeighbors h := hy ▸ Finset.mem_singleton_self y
    obtain ⟨dy,hyAdj⟩ := Finset.mem_filter.mp sy
    have pure : h∈M.pure y := by
      apply pure_iff.mpr
      refine ⟨hyAdj.symm,Finset.mem_compl.mp oh,?_⟩
      intro t dt ne adj
      have ht : t∈M.markedNeighbors h := Finset.mem_filter.mpr ⟨dt,adj.symm⟩
      exact ne (Finset.mem_singleton.mp (hy ▸ ht))
    have spec := M.mate_spec (M.four_leaf four dy)
    have hn : z≠M.mate y := fun e => (Finset.mem_compl.mp oz) (e.symm ▸ spec.1)
    simpa only [hit,if_neg hn] using ((spec.2.2 h pure).2 z)

theorem full_marked_zero (four : M.D.card=4) {z : V} (oz : z∈M.O)
    (full : ∀ y∈M.D,M.G.Adj z y) {h : V} (oh : h∈M.O) : M.S h z=0 := by
  by_cases same : h=z
  · subst z; exact s_diag M.G h
  by_cases small : (M.markedNeighbors h).card≤1
  · exact M.small_marked_zero four oh oz small
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => M.A h t*M.A z t)
    (Finset.subset_univ M.D) (fun t _ _ => mul_nonneg (M.anonneg h t) (M.anonneg z t))
  have eq (t : V) (ht : t∈M.D) : M.A h t*M.A z t=M.A h t := by
    have one : M.A z t=1 := by simp [A,a,full t ht]
    rw [one,mul_one]
  rw [Finset.sum_congr rfl eq,M.marked_count,← c_eq] at sub
  change ((M.markedNeighbors h).card : ℤ) ≤ M.C h z at sub
  have off := s_off M.G same
  have a0 := M.anonneg h z
  have n := M.sne h z
  change M.S h z=2-M.C h z-M.A h z at off
  omega

theorem four_leaf_exact {x z : V} (four : M.D.card=4) (leaf : M.δ x=1) (oz : z∈M.O) :
    M.S x z=M.A (M.mate x) z := by
  apply M.exact_if_budget leaf oz
  have seven := M.pure_seven leaf
  by_cases full : ∀ y∈M.D,M.G.Adj z y
  · have zero := Finset.sum_eq_zero (s := M.O) (fun _ hh => M.full_marked_zero four oz full hh)
    rw [zero,mul_zero]
    omega
  · push Not at full
    obtain ⟨y,hy,ny⟩ := full
    have ss : M.markedNeighbors z ⊂ M.D := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro eq
      have hy' : y∈M.markedNeighbors z := eq ▸ hy
      exact ny (Finset.mem_filter.mp hy').2
    have lt := Finset.card_lt_card ss
    have b := M.four_budget four oz
    have residual := M.residual_le_row (z := z)
    omega

theorem leaf_exact {x z : V} (leaf : M.δ x=1) (oz : z∈M.O) : M.S x z=M.A (M.mate x) z := by
  rcases M.support_size with three|four
  · exact M.three_leaf_exact three leaf oz
  · exact M.four_leaf_exact four leaf oz

end
end Conway691.Model

namespace Conway691.Model
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

/-- Commuting the two matrices at a pure neighbor determines the slack between two leaves. -/
theorem leaf_law {x y : V} (lx : M.δ x=1) (ly : M.δ y=1) :
    T 14 M.G x y = hit x (M.mate y)+hit (M.mate x) (M.mate y)+
      M.A (M.mate y) x+M.A (M.mate x) y := by
  have hx := M.mark.mpr (show 0<M.δ x by omega)
  have seven := M.pure_seven lx
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(M.pure x).card by omega)
  have sig := (M.mate_spec lx).2.2 i hi
  have eq := M.signal_eq hx sig y
  obtain ⟨_,oi,only⟩ := M.pure_char hi
  have marked := (M.mate_spec ly).1
  have inner : (∑ h∈M.D, M.A i h*M.A (M.mate y) h)=M.A (M.mate y) x := by
    calc _ = ∑ h∈M.D, hit x h*M.A (M.mate y) h :=
               Finset.sum_congr rfl (fun h hh => by rw [only h hh])
         _ = _ := by simp [hit,ite_mul,hx]
  have outer : (∑ h∈M.O, M.A i h*M.S h y) = ∑ h∈M.O,M.A i h*M.A (M.mate y) h := by
    apply Finset.sum_congr rfl
    intro h oh
    rw [show M.S h y=M.S y h from s_symm M.G h y,M.leaf_exact ly oh]
  have total := M.split_O_D (fun h => M.A i h*M.A (M.mate y) h)
  rw [inner,← c_eq] at total
  have ne : i≠M.mate y := fun e => (Finset.mem_compl.mp oi) (e.symm ▸ marked)
  have off := s_off M.G ne
  change M.S i (M.mate y)=2-c M.G i (M.mate y)-M.A i (M.mate y) at off
  rw [only _ marked,sig.2] at off
  rw [outer,ly] at eq
  omega

theorem leaf_separate {x : V} (lx : M.δ x=1) : ¬M.G.Adj x (M.mate x) := by
  have eq := M.leaf_law lx lx
  have ne := (M.mate_spec lx).2.1
  have diag : T 14 M.G x x=1 := by simp only [T,s_diag,zero_add]; exact lx
  rw [diag,show hit x (M.mate x)=0 by simp [hit,ne],hit_self] at eq
  intro adj
  have one : M.A (M.mate x) x=1 := by simp [A,a,adj.symm]
  omega

theorem leaf_slack {x z : V} (lx : M.δ x=1) (lz : M.δ z=1) (ne : x≠z) :
    M.A (M.mate x) z≤M.S x z := by
  have eq := M.leaf_law lx lz
  have val : T 14 M.G x z=M.S x z := by simp [T,ne,S]
  have one (u v : V) : 0≤hit u v := by unfold hit; split <;> decide
  have o1 := one x (M.mate z)
  have o2 := one (M.mate x) (M.mate z)
  have o3 := M.anonneg (M.mate z) x
  omega

theorem mutual_unit {x : V} (lx : M.δ x=1) (mw : M.δ (M.mate x)=1) :
    M.S x (M.mate x)=1 := by
  have eq := M.leaf_law lx mw
  have paired := M.mate_reciprocal lx mw
  have ne := (M.mate_spec lx).2.1
  have val : T 14 M.G x (M.mate x)=M.S x (M.mate x) := by simp [T,Ne.symm ne,S]
  rw [val,paired,hit_self,show hit (M.mate x) x=0 by simp [hit,Ne.symm ne],
    show M.A x x=0 from a_diag M.G x,show M.A (M.mate x) (M.mate x)=0 from a_diag M.G _] at eq
  omega

def Room (u v : V) : Prop := u≠v ∧ ¬M.G.Adj u v ∧ M.C u v≤1 ∧
    (∀ z, M.G.Adj u z → 1≤M.S v z) ∧ (∀ z, M.G.Adj v z → 1≤M.S u z)

theorem four_slots (four : M.D.card=4) {x z : V} (lx : M.δ x=1) (ne : x≠z) :
    M.A (M.mate x) z≤M.S x z := by
  by_cases hz : z∈M.D
  · exact M.leaf_slack lx (M.four_leaf four hz) ne
  · exact (M.leaf_exact lx (Finset.mem_compl.mpr hz)).ge

theorem four_room (four : M.D.card=4) : ∃ u v, M.Room u v := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<M.D.card by omega)
  have lx := M.four_leaf four hx
  have wleaf := M.four_leaf four (M.mate_spec lx).1
  have ne := (M.mate_spec lx).2.1
  have na := M.leaf_separate lx
  have paired := M.mate_reciprocal lx wleaf
  refine ⟨x,M.mate x,Ne.symm ne,na,?_,?_,?_⟩
  · have off := s_off M.G (Ne.symm ne)
    change M.S x (M.mate x)=2-M.C x (M.mate x)-M.A x (M.mate x) at off
    have unit := M.mutual_unit lx wleaf
    have pos := M.anonneg x (M.mate x)
    omega
  · intro z adj
    have sep : M.mate x ≠ z := fun e => na (e.symm ▸ adj)
    have slots := M.four_slots four wleaf sep
    rw [paired,show M.A x z=1 by simp [A,a,adj]] at slots
    exact slots
  · intro z adj
    have sep : x≠z := fun e => na (e.symm ▸ adj).symm
    have slots := M.four_slots four lx sep
    rw [show M.A (M.mate x) z=1 by simp [A,a,adj]] at slots
    exact slots

end
end Conway691.Model

/-! For three marked vertices the deficits are 2, 1 and 1. The internal counting identity forces both leaves to have the center as partner. -/

namespace Conway691.Model
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

structure Triple (u x y : V) : Prop where
  ux : u≠x
  uy : u≠y
  xy : x≠y
  marks : M.D={u,x,y}
  center : M.δ u=2
  left : M.δ x=1
  right : M.δ y=1

theorem three_shape (three : M.D.card=3) : ∃ u x y, M.Triple u x y := by
  obtain ⟨a,b,c,ab,ac,bc,marks⟩ := Finset.card_eq_three.mp three
  have pos (z : V) (hz : z∈({a,b,c} : Finset V)) := M.mark.mp (marks ▸ hz)
  have pa := pos a (by simp)
  have pb := pos b (by simp)
  have pc := pos c (by simp)
  have tot := M.sum_def
  rw [marks] at tot
  simp [ab,ac,bc] at tot
  by_cases twoA : M.δ a=2
  · exact ⟨a,b,c,ab,ac,bc,marks,twoA,by omega,by omega⟩
  by_cases twoB : M.δ b=2
  · exact ⟨b,a,c,Ne.symm ab,bc,ac,by rw [marks,Finset.insert_comm],twoB,by omega,by omega⟩
  · refine ⟨c,a,b,Ne.symm ac,Ne.symm bc,ab,?_,by omega,by omega,by omega⟩
    rw [marks]; ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

namespace Triple
variable {M} {u x y : V} (h : M.Triple u x y)
include h

theorem swapped : M.Triple u y x := by
  refine ⟨h.uy,h.ux,h.xy.symm,?_,h.center,h.right,h.left⟩
  rw [h.marks]; ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

theorem sum (f : V → ℤ) : ∑ z∈M.D,f z = f u+f x+f y := by
  simp [h.marks,h.ux,h.uy,h.xy,add_assoc]

theorem cut : 2*(M.S u x+M.S u y+M.S x y) = 6 + 6*(M.A u x+M.A u y)+4*M.A x y+
    ∑ r∈M.O,∑ t∈M.O,M.S r t := by
  have eq := M.inner_identity
  have sd (t : V) : M.S t t=0 := s_diag M.G t
  have ad (t : V) : M.A t t=0 := a_diag M.G t
  simp only [h.sum,sd,ad,h.center,h.left,h.right,
    show M.A x u=M.A u x from a_symm M.G x u,show M.A y u=M.A u y from a_symm M.G y u,
    show M.A y x=M.A x y from a_symm M.G y x,show M.S x u=M.S u x from s_symm M.G x u,
    show M.S y u=M.S u y from s_symm M.G y u,show M.S y x=M.S x y from s_symm M.G y x] at eq
  linarith only [eq]

theorem center_zero : M.A u x=0 ∧ M.A u y=0 := by
  have limit (i j : V) (ne : i≠j) : M.S i j≤2-M.A i j := by
    have off := s_off M.G ne
    have nonneg := c_nonneg M.G i j
    change s M.G i j ≤ 2-a M.G i j
    omega
  have bounds := h.cut
  have rem := M.residual_nonneg
  have ux := limit u x h.ux
  have uy := limit u y h.uy
  have xy := limit x y h.xy
  have nux := M.anonneg u x
  have nuy := M.anonneg u y
  have nxy := M.anonneg x y
  omega

theorem outer_neighbors (t : V) :
    (∑ z∈M.O,M.A t z)=14-M.δ t-M.A t u-M.A t x-M.A t y := by
  have eq := M.split_O_D (M.A t)
  rw [h.sum,M.sum_neighbors] at eq
  omega

omit h in
theorem outer_leaf {t : V} (lt : M.δ t=1) :
    ∑ z∈M.O,M.S t z=∑ z∈M.O,M.A (M.mate t) z :=
  Finset.sum_congr rfl (fun _ oz => M.leaf_exact lt oz)

theorem left_row : (∑ z∈M.O,M.S x z)+M.S u x+M.S x y=14+M.A x y := by
  obtain ⟨zero,_⟩ := h.center_zero
  have eq := M.split_O_D (M.S x)
  rw [M.row_budget,h.sum,h.sum,h.center,h.left,h.right,
    show M.A x u=M.A u x from a_symm M.G x u,zero,
    show M.S x u=M.S u x from s_symm M.G x u,show M.S x x=0 from s_diag M.G x,
    show M.A x x=0 from a_diag M.G x] at eq
  omega

theorem mate_center : M.mate x=u := by
  have spec := M.mate_spec h.left
  have mem := spec.1
  rw [h.marks] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with center|self|other
  · exact center
  · exact False.elim (spec.2.1 self)
  have yx : M.mate y=x := by
    have ly : M.δ (M.mate x)=1 := other ▸ h.right
    simpa only [other] using M.mate_reciprocal h.left ly
  have na := M.leaf_separate h.left
  rw [other] at na
  have xy : M.A x y=0 := by simp [A,a,na]
  obtain ⟨ux,uy⟩ := h.center_zero
  have xo := outer_leaf (M := M) h.left
  have yo := outer_leaf (M := M) h.right
  have outX := h.outer_neighbors x
  have outY := h.outer_neighbors y
  have xrow := h.left_row
  have yrow := h.swapped.left_row
  have cut := h.cut
  have rem := M.residual_nonneg
  have s0 := M.sne x y
  rw [other] at xo
  rw [yx] at yo
  rw [h.left,show M.A x u=M.A u x from a_symm M.G x u,ux,show M.A x x=0 from a_diag M.G x,xy] at outX
  rw [h.right,show M.A y u=M.A u y from a_symm M.G y u,uy,show M.A y x=M.A x y from a_symm M.G y x,
    xy,show M.A y y=0 from a_diag M.G y] at outY
  rw [show M.S y x=M.S x y from s_symm M.G y x,show M.A y x=M.A x y from a_symm M.G y x] at yrow
  omega

end Triple
end
end Conway691.Model

namespace Conway691.Model
open ConwayPacking
open scoped Classical BigOperators
noncomputable section
variable {M : Model} {u x y : V}

namespace Triple
variable (h : M.Triple u x y)
include h

theorem between_leaves : M.S x y=1 := by
  have eq := M.leaf_law h.left h.right
  obtain ⟨ux,uy⟩ := h.center_zero
  have val : T 14 M.G x y=M.S x y := by simp [T,h.xy,S]
  rw [val,h.mate_center,h.swapped.mate_center,hit_self,
    show hit x u=0 by simp [hit,h.ux],ux,uy] at eq
  omega

theorem center_slots : M.S u x=1+M.A x y := by
  have ext := outer_leaf (M := M) h.left
  rw [h.mate_center] at ext
  have adj := h.outer_neighbors u
  obtain ⟨ux,uy⟩ := h.center_zero
  rw [h.center,show M.A u u=0 from a_diag M.G u,ux,uy] at adj
  have row := h.left_row
  have xy := h.between_leaves
  omega

theorem no_residual : ∑ r∈M.O,∑ t∈M.O,M.S r t=0 := by
  have cut := h.cut
  obtain ⟨ux,uy⟩ := h.center_zero
  have sx := h.center_slots
  have sy := h.swapped.center_slots
  rw [show M.A y x=M.A x y from a_symm M.G y x] at sy
  have sxy := h.between_leaves
  omega

theorem ordinary_center {z : V} (oz : z∈M.O) : M.S u z=M.A x z+M.A y z := by
  have none := h.no_residual
  have sub := Finset.single_le_sum (s := M.O) (f := fun r => ∑ t∈M.O,M.S r t)
    (fun r _ => Finset.sum_nonneg (fun t _ => M.sne r t)) oz
  have pos := Finset.sum_nonneg (s := M.O) (f := M.S z) (fun t _ => M.sne z t)
  have row := M.split_O_D (M.S z)
  rw [M.row_budget,h.sum,h.sum,M.ordinary.mp oz,h.center,h.left,h.right,
    show M.S z u=M.S u z from s_symm M.G z u,show M.S z x=M.S x z from s_symm M.G z x,
    show M.S z y=M.S y z from s_symm M.G z y,M.leaf_exact h.left oz,M.leaf_exact h.right oz,
    h.mate_center,h.swapped.mate_center,show M.A z u=M.A u z from a_symm M.G z u,
    show M.A z x=M.A x z from a_symm M.G z x,show M.A z y=M.A y z from a_symm M.G z y] at row
  omega

theorem room : M.Room u x := by
  obtain ⟨ux,uy⟩ := h.center_zero
  have na : ¬M.G.Adj u x := by intro e; simp [A,a,e] at ux
  have ny : ¬M.G.Adj u y := by intro e; simp [A,a,e] at uy
  refine ⟨h.ux,na,?_,?_,?_⟩
  · have slots := h.center_slots
    have off := s_off M.G h.ux
    change M.S u x=2-M.C u x-M.A u x at off
    have lim := M.anonneg x y
    omega
  · intro z adj
    have oz : z∈M.O := by
      apply Finset.mem_compl.mpr
      rw [h.marks]; simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact adj.ne rfl
      · exact na adj
      · exact ny adj
    rw [M.leaf_exact h.left oz,h.mate_center]
    simp [A,a,adj]
  · intro z adj
    by_cases marked : z∈M.D
    · rw [h.marks] at marked
      simp only [Finset.mem_insert,Finset.mem_singleton] at marked
      rcases marked with rfl|rfl|rfl
      · exact False.elim (na adj.symm)
      · exact False.elim (adj.ne rfl)
      · rw [h.swapped.center_slots]
        have := M.anonneg z x
        omega
    · rw [h.ordinary_center (Finset.mem_compl.mpr marked),show M.A x z=1 by simp [A,a,adj]]
      have := M.anonneg y z
      omega

end Triple

theorem completion (M : Model) : ∃ u v, M.Room u v := by
  rcases M.support_size with three|four
  · obtain ⟨u,x,y,h⟩ := M.three_shape three
    exact ⟨u,x,h.room⟩
  · exact M.four_room four

theorem room_codegree {z v : V} (ne : v≠z) (sl : 1≤M.S v z) :
    (M.G.neighborSet v ∩ M.G.neighborSet z).ncard ≤ if M.G.Adj v z then 0 else 1 := by
  have off := s_off M.G ne
  change s M.G v z≥1 at sl
  unfold c a at off
  by_cases adj : M.G.Adj v z
  · rw [if_pos adj] at off ⊢
    omega
  · rw [if_neg adj] at off ⊢
    omega

end
end Conway691.Model

/-! The extremal counts and maximum-degree estimate below are from the merged upstream
reduction by Cryptokraken974, Apache License 2.0. -/

namespace ConwayResearch
open SimpleGraph
open scoped Classical BigOperators

lemma c50_counts
    (a : Fin 99 → Fin 99 → ℤ)
    (asymm : ∀ x y, a x y = a y x)
    (a0 : ∀ x, a x x = 0)
    (abin : ∀ x y, a x y * a x y = a x y)
    (total : (∑ x, ∑ y, a x y) = 1386)
    (cap : ∀ x y, x ≠ y → (∑ z, a x z * a y z) + a x y ≤ 2) :
    ∀ x y, x ≠ y → (∑ z, a x z * a y z) + a x y = 2 := by
  classical
  let d (x : Fin 99) := ∑ y, a x y
  let c (x y : Fin 99) := ∑ z, a x z * a y z
  have dc (x : Fin 99) : c x x = d x := by simp [c, d, abin]
  have sumd : ∑ x, d x = 1386 := total
  have col (z : Fin 99) : ∑ x, a x z = d z := by
    unfold d
    exact Finset.sum_congr rfl (fun x _ ↦ asymm x z)
  have cc (x : Fin 99) : ∑ y, c x y = ∑ z, a x z * d z := by
    unfold c
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, col]
  have sq : ∑ x, ∑ y, c x y = ∑ z, d z ^ 2 := by
    simp_rw [cc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, col, pow_two]
  let slack (x y : Fin 99) := (if x = y then d x - 2 else 0) + 2 - c x y - a x y
  have nonneg (x y : Fin 99) : 0 ≤ slack x y := by
    by_cases h : x = y
    · subst y; simp [slack, dc, a0]
    · have hc := cap x y h
      change c x y + a x y ≤ 2 at hc
      simp only [slack, if_neg h]; omega
  have row (x : Fin 99) : ∑ y, slack x y = 196 - ∑ y, c x y := by
    simp only [slack, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    change d x - 2 + _ - _ - d x = _
    ring
  have tt : ∑ x, ∑ y, slack x y = 19404 - ∑ z, d z ^ 2 := by
    simp_rw [row]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sq]
    norm_num
  have lin (x : Fin 99) : (d x - 14)^2 = d x^2 - 28 * d x + 196 := by ring
  have ss : ∑ x, (d x - 14)^2 = ∑ x, d x^2 - 19404 := by
    simp_rw [lin]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sumd,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have pos : 0 ≤ ∑ x, (d x - 14)^2 := Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  have zero : ∑ x, ∑ y, slack x y = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun x _ ↦
      Finset.sum_nonneg (s := Finset.univ) (fun y _ ↦ nonneg x y))
    omega
  intro x y h
  have zr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg (fun j _ ↦ nonneg i j))).mp zero x (Finset.mem_univ x)
  have zv := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ nonneg x j)).mp zr y (Finset.mem_univ y)
  change c x y + a x y = 2
  simp only [slack, if_neg h] at zv
  omega

theorem boundMatrix
    (A : Fin 99 → Fin 99 → ℤ) (h : ℤ)
    (sym : ∀ x y, A x y = A y x)
    (diag : ∀ x, A x x = 0)
    (bin : ∀ x y, A x y = 0 ∨ A x y = 1)
    (total : (∑ x, ∑ y, A x y) = 1386 - 2*h)
    (cap : ∀ x y, x ≠ y → (∑ z, A x z * A y z) + A x y ≤ 2) :
    ∀ x, 183 * ((∑ y, A x y) - 14) ≤ 54*h := by
  classical
  let d (x : Fin 99) := ∑ y, A x y
  let b (x : Fin 99) := d x - 14
  let c (x y : Fin 99) := ∑ z, A x z * A y z
  let t (x : Fin 99) := 196 - ∑ z, A x z * d z
  have ann (x y : Fin 99) : 0 ≤ A x y := by rcases bin x y with h|h <;> omega
  have idm (x y : Fin 99) : A x y * A x y = A x y := by
    rcases bin x y with h|h <;> simp [h]
  have diagC (x : Fin 99) : c x x = d x := by simp [c, d, idm]
  have cnn (x y : Fin 99) : 0 ≤ c x y :=
    Finset.sum_nonneg (fun z _ ↦ mul_nonneg (ann x z) (ann y z))
  have col (z : Fin 99) : ∑ x, A x z = d z := by
    exact Finset.sum_congr rfl (fun x _ ↦ sym x z)
  have sumC (x : Fin 99) : ∑ y, c x y = ∑ z, A x z * d z := by
    unfold c
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, col]
  let slack (x y : Fin 99) := (if x = y then d x - 2 else 0) + 2 - c x y - A x y
  have nsl (x y : Fin 99) : 0 ≤ slack x y := by
    by_cases h : x = y
    · subst y; simp [slack, diagC, diag]
    · have hc := cap x y h
      change c x y + A x y ≤ 2 at hc
      simp only [slack, if_neg h]; omega
  have pos (x : Fin 99) : 0 ≤ t x := by
    have row : ∑ y, slack x y = t x := by
      simp only [slack, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      change d x - 2 + _ - _ - d x = 196 - _
      rw [sumC]
      ring
    rw [← row]
    exact Finset.sum_nonneg (fun j _ ↦ nsl x j)
  have sumd : ∑ i, d i = 1386 - 2*h := total
  have sumb : ∑ i, b i = -(2*h) := by
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sumd]
    ring
  have sumt : ∑ i, t i + ∑ i, (b i)^2 = 56*h := by
    have sq : ∑ i, ∑ j, A i j * d j = ∑ j, d j ^ 2 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, col, pow_two]
    have lin (x : Fin 99) : (b x)^2 = d x^2 - 28 * d x + 196 := by unfold b; ring
    simp_rw [lin]
    simp only [t, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, ← Finset.mul_sum, sumd]
    ring
  have tb (i : Fin 99) : t i = -14*b i - ∑ j, A i j * b j := by
    simp only [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change 196 - _ = -14*d i - -14*14 - (_ - d i * 14)
    ring
  intro i
  have neigh : ∑ j, A i j * t j = 196*b i + 14*t i - ∑ k, c i k * b k := by
    have cs : ∑ j, A i j * (∑ k, A j k * b k) = ∑ k, c i k * b k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      unfold c
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [sym j k]
      ring
    calc
      ∑ j, A i j * t j = -14*(∑ j, A i j * b j) - ∑ k, c i k * b k := by
        conv_lhs => enter [2,j]; rw [tb j, mul_sub, mul_left_comm]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cs]
      _ = _ := by linarith [tb i]
  have compare : ∑ j, A i j * t j ≤ ∑ j, t j := by
    apply Finset.sum_le_sum
    intro j _
    rcases bin i j with h0|h1
    · simpa only [h0, zero_mul] using pos j
    · simp [h1]
  have lower : ∑ j, (-(b j) + (if i = j then -13*b i else 0)) ≤
      ∑ j, (b j^2 - c i j*b j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp only [if_true, diagC, b]; nlinarith
    · simp only [if_neg hij, add_zero]
      have hc := cap i j hij
      change c i j + A i j ≤ 2 at hc
      have hc' : c i j ≤ 2 := by linarith [ann i j]
      by_cases hb : 0 < b j
      · have aux : 0 ≤ b j + 1 - c i j := by omega
        nlinarith [mul_nonneg (le_of_lt hb) aux]
      · by_cases hz : b j = 0
        · simp [hz]
        · have aux : b j + 1 - c i j ≤ 0 := by have := cnn i j; omega
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hb) aux]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, sumb, Finset.sum_sub_distrib] at lower
  change 183*b i ≤ 54*h
  linarith [pos i]


open scoped Classical

/-- Every admissible packing satisfies this inequality at every vertex, at every edge count. -/
theorem degreeStability (G : SimpleGraph (Fin 99))
    (hcap : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) :
    ∀ x, 183*((G.degree x : ℤ)-14) ≤ 54*(693 - G.edgeSet.ncard : ℤ) := by
  classical
  let c50A (G : SimpleGraph (Fin 99)) (x y : Fin 99) : ℤ := if G.Adj x y then 1 else 0
  have row (G : SimpleGraph (Fin 99)) (x : Fin 99) : ∑ y, c50A G x y = (G.degree x : ℤ) := by
    simp only [c50A, Finset.sum_boole]
    congr 2
    ext y
    simp
  have total : ∑ x, ∑ y, c50A G x y = 1386 - 2*(693 - G.edgeSet.ncard : ℤ) := by
    simp_rw [row]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    have he : G.edgeFinset.card = G.edgeSet.ncard := by
      simp only [← G.coe_edgeFinset, Set.ncard_coe_finset]
    rw [he]
    push_cast
    ring
  have c50_commonA (G : SimpleGraph (Fin 99)) (x y : Fin 99) :
      ∑ z, c50A G x z * c50A G y z =
        ((G.neighborSet x ∩ G.neighborSet y).ncard : ℤ) := by
    classical
    have h (z : Fin 99) : c50A G x z * c50A G y z =
        (if G.Adj x z ∧ G.Adj y z then 1 else 0 : ℤ) := by
      by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [c50A, hx, hy]
    simp_rw [h]
    rw [Finset.sum_boole]
    have hset : (↑(Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)) : Set (Fin 99)) =
        G.neighborSet x ∩ G.neighborSet y := by ext z; simp
    rw [← hset, Set.ncard_coe_finset]
  have symm (x y : Fin 99) : c50A G x y = c50A G y x := by
    simp only [c50A, G.adj_comm x y]
  have bot (x : Fin 99) : c50A G x x = 0 := by simp [c50A]
  have caps (x y : Fin 99) (h : x ≠ y) :
      (∑ z, c50A G x z * c50A G y z) + c50A G x y ≤ 2 := by
    rw [c50_commonA]
    obtain ⟨hn, he⟩ := hcap x y h
    by_cases hadj : G.Adj x y
    · have := he hadj
      simp only [c50A, if_pos hadj]
      omega
    · simp only [c50A, if_neg hadj]
      omega
  have bin (x y : Fin 99) : c50A G x y = 0 ∨ c50A G x y = 1 := by
    by_cases h : G.Adj x y <;> simp [c50A, h]
  intro x
  have r := boundMatrix (c50A G) _ symm bot bin total caps x
  rwa [row] at r

/-- A packing with at least 690 edges has maximum degree at most fourteen. -/
theorem denseMaxDegree (G : SimpleGraph (Fin 99))
    (edges : 690 ≤ G.edgeSet.ncard)
    (hcap : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) :
    ∀ x, G.degree x ≤ 14 := by
  intro x
  have h := degreeStability G hcap x
  omega

end ConwayResearch

/-! The insertion criterion and deficiency sum are from the merged upstream reduction by galkatz373, Apache License 2.0. -/

namespace ConwayResearch
open SimpleGraph
open scoped Classical

private theorem edge_adj_iff {V : Type*} {u v x y : V} (huv : u ≠ v) :
    (SimpleGraph.edge u v).Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h | h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

private theorem edgeSet_add_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have heq : (G ⊔ SimpleGraph.edge u v).edgeSet = insert s(u, v) G.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.edgeSet_sup, Set.mem_union, Set.mem_insert_iff,
        SimpleGraph.mem_edgeSet, edge_adj_iff huv, Sym2.eq_iff]
      tauto
  rw [heq]
  have hnotmem : s(u, v) ∉ G.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnot
  exact Set.ncard_insert_of_notMem hnotmem (Set.toFinite G.edgeSet)

theorem valid_of_add_edge {G : SimpleGraph (Fin 99)}
    (hpack : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1))
    {u v : Fin 99} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (huv_cn : (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1)
    (huz : ∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1)
    (hvz : ∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1) :
    let K := G ⊔ SimpleGraph.edge u v
    K.edgeSet.ncard = G.edgeSet.ncard + 1 ∧
    ∀ x y, x ≠ y →
      (K.neighborSet x ∩ K.neighborSet y).ncard ≤ 2 ∧
      (K.Adj x y → (K.neighborSet x ∩ K.neighborSet y).ncard ≤ 1) := by
  classical
  intro K
  refine ⟨edgeSet_add_edge G huv hnot, ?_⟩
  have hKadj : ∀ a b, K.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    simp only [K, SimpleGraph.sup_adj, edge_adj_iff huv]
  have hpair_u : ∀ y : Fin 99, y ≠ u → y ≠ v →
      (K.neighborSet u ∩ K.neighborSet y).ncard ≤ 2 ∧
      (K.Adj u y → (K.neighborSet u ∩ K.neighborSet y).ncard ≤ 1) := by
    intro y hyu hyv
    have hKuy : K.Adj u y ↔ G.Adj u y := by
      rw [hKadj]; exact ⟨fun h => by rcases h with h | ⟨_, h⟩ | ⟨h, _⟩; exact h; exact absurd h hyv; exact absurd h huv, Or.inl⟩
    by_cases hvy : G.Adj v y
    · have hsub : K.neighborSet u ∩ K.neighborSet y ⊆ insert v (G.neighborSet u ∩ G.neighborSet y) := by
        intro z hz
        rcases hz with ⟨huz', hyz'⟩
        simp only [SimpleGraph.mem_neighborSet, hKadj] at huz' hyz'
        by_cases hzv : z = v
        · simp [hzv]
        · right
          refine ⟨?_, ?_⟩
          · rcases huz' with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hzv
            · exact absurd h huv
          · rcases hyz' with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
      have hcard_le : (K.neighborSet u ∩ K.neighborSet y).ncard ≤
          (G.neighborSet u ∩ G.neighborSet y).ncard + 1 := by
        calc (K.neighborSet u ∩ K.neighborSet y).ncard
            ≤ (insert v (G.neighborSet u ∩ G.neighborSet y)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (G.neighborSet u ∩ G.neighborSet y).ncard + 1 := Set.ncard_insert_le _ _
      have hbd := hvz y hvy
      by_cases huy : G.Adj u y
      · simp only [huy, ↓reduceIte] at hbd
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [huy, ↓reduceIte] at hbd
        exact ⟨by omega, fun hk => absurd (hKuy.mp hk) huy⟩
    · have heq : K.neighborSet u ∩ K.neighborSet y = G.neighborSet u ∩ G.neighborSet y := by
        ext z
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
        constructor
        · rintro ⟨h1, h2⟩
          have h2' : G.Adj y z := by
            rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
          have hzv : z ≠ v := fun h => hvy (h ▸ h2'.symm)
          refine ⟨?_, h2'⟩
          rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hzv
          · exact absurd h huv
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl h1, Or.inl h2⟩
      rw [heq, hKuy]
      exact hpack u y hyu.symm
  have hpair_v : ∀ y : Fin 99, y ≠ v → y ≠ u →
      (K.neighborSet v ∩ K.neighborSet y).ncard ≤ 2 ∧
      (K.Adj v y → (K.neighborSet v ∩ K.neighborSet y).ncard ≤ 1) := by
    intro y hyv hyu
    have hKvy : K.Adj v y ↔ G.Adj v y := by
      rw [hKadj]; exact ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨_, h⟩; exact h; exact absurd h huv.symm; exact absurd h hyu, Or.inl⟩
    by_cases huy : G.Adj u y
    · have hsub : K.neighborSet v ∩ K.neighborSet y ⊆ insert u (G.neighborSet v ∩ G.neighborSet y) := by
        intro z hz
        rcases hz with ⟨hvz', hyz'⟩
        simp only [SimpleGraph.mem_neighborSet, hKadj] at hvz' hyz'
        by_cases hzu : z = u
        · simp [hzu]
        · right
          refine ⟨?_, ?_⟩
          · rcases hvz' with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h huv.symm
            · exact absurd h hzu
          · rcases hyz' with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
      have hcard_le : (K.neighborSet v ∩ K.neighborSet y).ncard ≤
          (G.neighborSet v ∩ G.neighborSet y).ncard + 1 := by
        calc (K.neighborSet v ∩ K.neighborSet y).ncard
            ≤ (insert u (G.neighborSet v ∩ G.neighborSet y)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (G.neighborSet v ∩ G.neighborSet y).ncard + 1 := Set.ncard_insert_le _ _
      have hbd := huz y huy
      by_cases hvy : G.Adj v y
      · simp only [hvy, ↓reduceIte] at hbd
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [hvy, ↓reduceIte] at hbd
        exact ⟨by omega, fun hk => absurd (hKvy.mp hk) hvy⟩
    · have heq : K.neighborSet v ∩ K.neighborSet y = G.neighborSet v ∩ G.neighborSet y := by
        ext z
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
        constructor
        · rintro ⟨h1, h2⟩
          have h2' : G.Adj y z := by
            rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hyu
            · exact absurd h hyv
          have hzu : z ≠ u := fun h => huy (h ▸ h2'.symm)
          refine ⟨?_, h2'⟩
          rcases h1 with h | ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h huv.symm
          · exact absurd h hzu
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl h1, Or.inl h2⟩
      rw [heq, hKvy]
      exact hpack v y hyv.symm
  intro x y hxy
  by_cases hxu : x = u
  · subst x
    by_cases hyv : y = v
    · subst y
      have heq : K.neighborSet u ∩ K.neighborSet v = G.neighborSet u ∩ G.neighborSet v := by
        ext z
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
        constructor
        · rintro ⟨h1, h2⟩
          have hzu : z ≠ u := fun h => by
            subst z; rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact G.ne_of_adj h rfl
            · exact huv h
            · exact huv h
          have hzv : z ≠ v := fun h => by
            subst z; rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact G.ne_of_adj h rfl
            · exact huv h.symm
            · exact huv h.symm
          refine ⟨?_, ?_⟩
          · rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hzv
            · exact absurd h huv
          · rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h huv.symm
            · exact absurd h hzu
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩
      rw [heq]; exact ⟨by omega, fun _ => huv_cn⟩
    · exact hpair_u y hxy.symm hyv
  · by_cases hxv : x = v
    · subst x
      by_cases hyu : y = u
      · subst y
        have heq : K.neighborSet v ∩ K.neighborSet u = G.neighborSet u ∩ G.neighborSet v := by
          rw [Set.inter_comm]
          ext z
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
          constructor
          · rintro ⟨h1, h2⟩
            have hzu : z ≠ u := fun h => by
              subst z; rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact G.ne_of_adj h rfl
              · exact huv h
              · exact huv h
            have hzv : z ≠ v := fun h => by
              subst z; rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
              · exact G.ne_of_adj h rfl
              · exact huv h.symm
              · exact huv h.symm
            refine ⟨?_, ?_⟩
            · rcases h1 with h | ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hzv
              · exact absurd h huv
            · rcases h2 with h | ⟨h, _⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h huv.symm
              · exact absurd h hzu
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩
        rw [heq]; exact ⟨by omega, fun _ => huv_cn⟩
      · exact hpair_v y hxy.symm hyu
    · by_cases hyu : y = u
      · subst y
        rw [Set.inter_comm, K.adj_comm]
        exact hpair_u x hxu hxv
      · by_cases hyv : y = v
        · subst y
          rw [Set.inter_comm, K.adj_comm]
          exact hpair_v x hxv hxu
        · have heq : K.neighborSet x ∩ K.neighborSet y = G.neighborSet x ∩ G.neighborSet y := by
            ext z
            simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, hKadj]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, ?_⟩
              · rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact h
                · exact absurd h hxu
                · exact absurd h hxv
              · rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact h
                · exact absurd h hyu
                · exact absurd h hyv
            · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, Or.inl h2⟩
          have hadj_iff : K.Adj x y ↔ G.Adj x y := by
            rw [hKadj]
            exact ⟨fun h => by rcases h with h | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h hxu; exact absurd h hxv, Or.inl⟩
          rw [heq, hadj_iff]
          exact hpack x y hxy

theorem deficiency_sum (G : SimpleGraph (Fin 99)) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ 14) :
    ∑ x : Fin 99, (14 - G.degree x) = 1386 - 2 * G.edgeSet.ncard := by
  have hhs : ∑ x : Fin 99, G.degree x = 2 * G.edgeSet.ncard := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, h2]
  have hsum_add : (∑ x : Fin 99, (14 - G.degree x)) + ∑ x : Fin 99, G.degree x = 1386 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ (Finset.univ : Finset (Fin 99)), (14 - G.degree x) + G.degree x = 14 :=
      fun x _ => Nat.sub_add_cancel (hdeg x)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  omega

end ConwayResearch

namespace ConwayResearch
open scoped Classical BigOperators

def Local691 : Prop :=
  ∀ G : SimpleGraph (Fin 99), G.edgeSet.ncard = 691 →
    (∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) →
    (∀ x, G.degree x ≤ 14) →
    (∑ x : Fin 99, (14 - G.degree x) = 4) →
    ∃ u v : Fin 99, u ≠ v ∧ ¬ G.Adj u v ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 ∧
      (∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1)

/-- Local admissible non-edge existence for a 692-edge Conway-99 packing (deficiency `2`). -/
def Local692 : Prop :=
  ∀ G : SimpleGraph (Fin 99), G.edgeSet.ncard = 692 →
    (∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1)) →
    (∀ x, G.degree x ≤ 14) →
    (∑ x : Fin 99, (14 - G.degree x) = 2) →
    ∃ u v : Fin 99, u ≠ v ∧ ¬ G.Adj u v ∧
      (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 ∧
      (∀ z ∈ G.neighborSet u, (G.neighborSet v ∩ G.neighborSet z).ncard ≤ if G.Adj v z then 0 else 1) ∧
      (∀ z ∈ G.neighborSet v, (G.neighborSet u ∩ G.neighborSet z).ncard ≤ if G.Adj u z then 0 else 1)

end ConwayResearch

/-! Checked endpoint certificates for the two edge counts. -/

open ConwayPacking
open scoped Classical BigOperators

theorem ConwayResearch.step691 : ConwayResearch.Local691 := by
  intro G _ hcap hdeg hsum
  have cap : packed G := by
    intro x y ne
    obtain ⟨common,adjacent⟩ := hcap x y ne
    unfold c a
    by_cases h : G.Adj x y
    · rw [if_pos h]
      have := adjacent h
      omega
    · rw [if_neg h]
      omega
  have hd (x : Fin 99) : 0 ≤ d 14 G x := by
    unfold d
    have := hdeg x
    omega
  have total : ∑ z, d 14 G z = 4 := by
    calc ∑ z, d 14 G z = ∑ z, ((14-G.degree z : ℕ) : ℤ) := by
           apply Finset.sum_congr rfl
           intro z _
           rw [Nat.cast_sub (hdeg z)]
           rfl
         _ = 4 := by exact_mod_cast hsum

  let M : Conway691.Model := ⟨G,cap,hd,total⟩
  obtain ⟨u,v,ne,na,count,left,right⟩ := M.completion
  refine ⟨u,v,ne,na,?_,?_,?_⟩
  · change (((G.neighborSet u ∩ G.neighborSet v).ncard : ℕ) : ℤ) ≤ 1 at count
    omega
  · intro z hz
    have adj : G.Adj u z := hz
    have vz : v≠z := fun e => na (e.symm ▸ adj)
    exact Conway691.Model.room_codegree vz (left z adj)
  · intro z hz
    have adj : G.Adj v z := hz
    have uz : u≠z := fun e => na (e.symm ▸ adj).symm
    exact Conway691.Model.room_codegree uz (right z adj)


theorem ConwayResearch.step692 : ConwayResearch.Local692 := by
  intro G _ hcap hdeg hsum
  have cap : packed G := by
    intro x y ne
    obtain ⟨common,adjacent⟩ := hcap x y ne
    unfold c a
    by_cases h : G.Adj x y
    · rw [if_pos h]
      have := adjacent h
      omega
    · rw [if_neg h]
      omega
  have hd (x : Fin 99) : 0 ≤ d 14 G x := by
    unfold d
    have := hdeg x
    omega
  have total : ∑ z, d 14 G z = 2 := by
    calc ∑ z, d 14 G z = ∑ z, ((14-G.degree z : ℕ) : ℤ) := by
           apply Finset.sum_congr rfl
           intro z _
           rw [Nat.cast_sub (hdeg z)]
           rfl
         _ = 2 := by exact_mod_cast hsum
  obtain ⟨u,v,ne,nonadj,_,one,left,right⟩ :=
    ConwayPacking.complete 14 (by decide) (by norm_num) G cap hd total
  exact ⟨u,v,ne,nonadj,one.le,left,right⟩

/-! Completing a graph on 99 vertices whose adjacent pairs have at most one common
neighbor and whose distinct nonadjacent pairs have at most two common neighbors. -/

namespace ConwayResearch
open scoped Classical BigOperators


abbrev Bound (G : SimpleGraph (Fin 99)) : Prop := ∀ x y, x≠y →
    (G.neighborSet x ∩ G.neighborSet y).ncard≤2 ∧
    (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard≤1)

abbrev ConwayRegular (G : SimpleGraph (Fin 99)) : Prop := G.IsSRGWith 99 14 1 2

/-- At the extremal edge count the degree and both codegree bounds are attained. -/
theorem regular693 (G : SimpleGraph (Fin 99)) (edges : G.edgeSet.ncard=693) (cap : Bound G) :
    ConwayRegular G := by
  let a := ConwayPacking.a G
  have degrees := denseMaxDegree G (by omega) cap
  have sum := deficiency_sum G degrees
  rw [edges] at sum
  have normal (x : Fin 99) : G.degree x=14 := by
    have le := Finset.single_le_sum (s := Finset.univ) (f := fun x => 14-G.degree x)
      (fun t _ => Nat.zero_le _) (Finset.mem_univ x)
    have upper := degrees x
    omega
  have asq (x y : Fin 99) : a x y*a x y=a x y := by
    change ConwayPacking.a G x y * ConwayPacking.a G x y = ConwayPacking.a G x y
    rcases ConwayPacking.a_cases G x y with e|e <;> rw [e] <;> decide
  have total : ∑ x,∑ y,a x y=1386 := by
    change ∑ x,∑ y,ConwayPacking.a G x y=1386
    simp_rw [ConwayPacking.a_sum,normal]
    norm_num
  have base (x y : Fin 99) (ne : x≠y) : (∑ z,a x z*a y z)+a x y≤2 := by
    obtain ⟨lim,edge⟩ := cap x y ne
    change (∑ z,ConwayPacking.a G x z*ConwayPacking.a G y z)+ConwayPacking.a G x y≤2
    rw [← ConwayPacking.c_eq]
    unfold ConwayPacking.c ConwayPacking.a
    by_cases adj : G.Adj x y
    · rw [if_pos adj]; have := edge adj; omega
    · rw [if_neg adj]; omega
  have both := c50_counts a (ConwayPacking.a_symm G) (ConwayPacking.a_diag G) asq total base
  have exactCount (x y : Fin 99) (ne : x≠y) :
      (((G.commonNeighbors x y).ncard : ℕ):ℤ) + (if G.Adj x y then 1 else 0) = 2 := by
    have eq := both x y ne
    change (∑ z,ConwayPacking.a G x z*ConwayPacking.a G y z)+ConwayPacking.a G x y=2 at eq
    rw [← ConwayPacking.c_eq] at eq
    exact eq
  refine ⟨by decide,normal,?_,?_⟩
  · intro x y adj
    rw [Set.fintypeCard_eq_ncard]
    have count := exactCount x y adj.ne
    rw [if_pos adj] at count
    omega
  · intro x y ne nonadj
    rw [Set.fintypeCard_eq_ncard]
    have count := exactCount x y ne
    rw [if_neg nonadj] at count
    omega

theorem complete692 (G : SimpleGraph (Fin 99)) (edges : G.edgeSet.ncard=692) (cap : Bound G) :
    ∃ u v, u≠v ∧ ¬G.Adj u v ∧ ConwayRegular (G ⊔ SimpleGraph.edge u v) := by
  have degrees := denseMaxDegree G (by omega) cap
  have total := deficiency_sum G degrees
  obtain ⟨u,v,ne,na,c,left,right⟩ := step692 G edges cap degrees (by omega)
  obtain ⟨card,packed⟩ := valid_of_add_edge cap ne na c left right
  exact ⟨u,v,ne,na,regular693 _ (by omega) packed⟩

/-- Two successive edge insertions complete every 691-edge packing on 99 vertices. -/
theorem complete691 (G : SimpleGraph (Fin 99)) (edges : G.edgeSet.ncard=691) (cap : Bound G) :
    ∃ u v x y, u≠v ∧ ¬G.Adj u v ∧ x≠y ∧ ¬(G ⊔ SimpleGraph.edge u v).Adj x y ∧
      ConwayRegular ((G ⊔ SimpleGraph.edge u v) ⊔ SimpleGraph.edge x y) := by
  have degrees := denseMaxDegree G (by omega) cap
  have total := deficiency_sum G degrees
  obtain ⟨u,v,ne,na,c,left,right⟩ := step691 G edges cap degrees (by omega)
  obtain ⟨card,packed⟩ := valid_of_add_edge cap ne na c left right
  obtain ⟨x,y,sep,missing,regular⟩ := complete692 _ (by omega) packed
  exact ⟨u,v,x,y,ne,na,sep,missing,regular⟩

end ConwayResearch

#print axioms ConwayResearch.complete691
#print axioms ConwayResearch.complete692
