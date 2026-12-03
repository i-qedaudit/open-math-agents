import OMAReductions.R_Conway99Graph_conway99Graph_R1_H2_R1
import Mathlib

-- Credit: @i-qedaudit
/-!
# Completing a 99-vertex packing with 692 edges

Two units of degree deficit force two nonadjacent vertices of degree 13. Every
ordinary vertex with at most one unused common-neighbor slot has every incident
edge in a triangle, by the handshake lemma on its neighbors. This forces the
two deficient vertices to share exactly one neighbor and leaves room for their
edge. The counting argument applies to every even degree k with 2|V| = k²+2.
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
/-- Off the diagonal, the unused capacity is 2 minus the adjacency indicator and common-neighbor count. -/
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

open ConwayPacking
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1_H2_R1.H3 := by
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
