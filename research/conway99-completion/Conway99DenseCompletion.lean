import Mathlib

/-! # Unique completion of dense Conway packings

On 99 labeled vertices, every simple graph with at least 690 edges, at most one common
neighbor per adjacent pair and at most two per distinct nonadjacent pair extends to
exactly one strongly regular graph of parameters (99,14,1,2). The number of added edges
is 693 minus the original edge count. The proof makes no assumption of an existing
Conway graph. See the README for the counting argument and upstream contributions.
-/

namespace Conway690Base
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V]


/-- Integer adjacency indicator. -/
def a (G : SimpleGraph V) (x y : V) : ℤ := if G.Adj x y then 1 else 0
/-- Common-neighbor count. -/
def c (G : SimpleGraph V) (x y : V) : ℤ := (G.neighborSet x ∩ G.neighborSet y).ncard
/-- Degree deficit relative to the prescribed regular degree. -/
def d (k : ℤ) (G : SimpleGraph V) (x : V) : ℤ := k - (G.degree x : ℤ)
/-- Off the diagonal, the unused capacity is two minus the adjacency indicator and codegree. -/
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
end Conway690Base

namespace Conway690Base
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

theorem slack_le_row {G : SimpleGraph V} (cap : packed G) (x y : V) :
    s G x y ≤ ∑ z, s G x z :=
  Finset.single_le_sum (fun z _ => s_nonneg cap x z) (Finset.mem_univ y)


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
end Conway690Base

namespace Conway690Base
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
end Conway690Base

namespace Conway690Base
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
end Conway690Base

namespace Conway690
open Conway690Base
open scoped Classical BigOperators
noncomputable section
abbrev V := Fin 99
structure Model where
  G : SimpleGraph V
  cap : packed G
  nonneg : ∀ z, 0 ≤ d 14 G z
  total : 0 < ∑ z, d 14 G z ∧ (∑ z, d 14 G z) ≤ 6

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
theorem sum_def : 0 < ∑ x∈M.D,M.δ x ∧ (∑ x∈M.D,M.δ x)≤6 := by
  rw [supported_sum M.D _ M.outside]
  exact M.total
theorem row_budget (x : V) : ∑ y, M.S x y=14*M.δ x+∑ z∈M.D,M.A x z*M.δ z := by
  rw [row 14 (by norm_num)]
  rw [supported_sum M.D _ (fun z hz => by rw [M.outside z hz,mul_zero])]
theorem sum_neighbors (x : V) : ∑ z, M.A x z = 14-M.δ x := by rw [a_sum]; unfold δ d; ring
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


theorem support_range : 1≤M.D.card ∧ M.D.card≤6 := by
  have one : ∑ _x∈M.D,(1:ℤ) ≤ ∑ x∈M.D,M.δ x :=
    Finset.sum_le_sum (fun x hx => by have := M.mark.mp hx; omega)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at one
  have total := M.sum_def
  refine ⟨?_,by omega⟩
  by_contra! h
  have empty : M.D=∅ := Finset.card_eq_zero.mp (by omega)
  simp [empty] at total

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


theorem slack_cap (x y : V) : M.S x y≤2 := by
  by_cases same : x=y
  · subst y; rw [show M.S x x=0 from s_diag M.G x]; decide
  · have eq := s_off M.G same
    have pos := c_nonneg M.G x y
    have an := M.anonneg x y
    change M.S x y=2-c M.G x y-M.A x y at eq
    omega

theorem residual_row_zero (zero : ∑ r∈M.O,∑ t∈M.O,M.S r t=0) {i : V} (oi : i∈M.O) :
    ∑ t∈M.O,M.S i t=0 := by
  have bound := Finset.single_le_sum (s := M.O) (f := fun r => ∑ t∈M.O,M.S r t)
    (fun r _ => Finset.sum_nonneg (fun t _ => M.sne r t)) oi
  have pos := Finset.sum_nonneg (s := M.O) (f := M.S i) (fun t _ => M.sne i t)
  omega

def Room (u v : V) : Prop := u≠v ∧ ¬M.G.Adj u v ∧ M.C u v≤1 ∧
    (∀ z, M.G.Adj u z → 1≤M.S v z) ∧ (∀ z, M.G.Adj v z → 1≤M.S u z)

end Model
end
end Conway690

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem zero_on {P : Finset V} {f : V→ℤ} (pos : ∀ x∈P,0≤f x) (tot : ∑ x∈P,f x=0)
    {x : V} (hx : x∈P) : f x=0 := by
  have h := Finset.single_le_sum pos hx
  have n := pos x hx
  omega


theorem T_ordinary_left {i : V} (oi : i∈M.O) (z : V) : T 14 M.G i z=M.S i z := by
  have di := M.ordinary.mp oi
  change M.S i z+(if i=z then M.δ i else 0)=M.S i z
  simp [di]

theorem T_ordinary_right {j : V} (oj : j∈M.O) (z : V) : T 14 M.G z j=M.S z j := by
  by_cases eq : z=j
  · subst z; exact M.T_ordinary_left oj j
  · simp [T,eq,S]

end
end Conway690.Model

/- A pure ordinary neighbor of a deficient vertex is adjacent to no other deficient vertex. Count these neighbors by subtracting the common neighbors and direct incidences with other marks. -/

namespace Conway690Base
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pure_refined (G : SimpleGraph V) (P : Finset V) {x : V} (hx : x∈P) :
    (G.degree x : ℤ) ≤ (pureNeighbors G P x).card + 2*((P.card : ℤ)-1) - (∑ y∈P,s G x y) := by
  let forbidden (y : V) := (G.neighborFinset x ∩ G.neighborFinset y) ∪
    (if G.Adj x y then {y} else ∅)
  have small (y : V) (hy : y∈P.erase x) : ((forbidden y).card : ℤ) ≤ 2-s G x y := by
    have ne := Finset.ne_of_mem_erase hy
    have off := s_off G (Ne.symm ne)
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
  rw [G.card_neighborFinset_eq_degree] at cover
  have cZ : (G.degree x : ℤ) ≤ ((pureNeighbors G P x).card : ℤ)+(((P.erase x).biUnion forbidden).card : ℤ) := by exact_mod_cast cover
  have uZ : (((P.erase x).biUnion forbidden).card : ℤ) ≤ ∑ y∈P.erase x,((forbidden y).card : ℤ) := by exact_mod_cast uq
  have upper := Finset.sum_le_sum small
  rw [Finset.sum_sub_distrib,Finset.sum_const] at upper
  have erase := Finset.card_erase_add_one hx
  have e := Finset.sum_erase_add P (s G x) hx
  rw [s_diag,add_zero] at e
  simp only [nsmul_eq_mul] at upper
  omega

end
end Conway690Base

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

abbrev inside (x : V) : ℤ := ∑ y∈M.D,M.S x y
abbrev markedDegree (x : V) : ℤ := ∑ y∈M.D,M.A x y
abbrev weightedDegree (x : V) : ℤ := ∑ y∈M.D,M.A x y*M.δ y

theorem marked_nonneg (x : V) : 0 ≤ M.markedDegree x := Finset.sum_nonneg (fun y _ => M.anonneg x y)
theorem weighted_nonneg (x : V) : 0 ≤ M.weightedDegree x :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (M.anonneg x y) (M.nonneg y))
theorem inside_nonneg (x : V) : 0 ≤ M.inside x := Finset.sum_nonneg (fun y _ => M.sne x y)

theorem weighted_le (x : V) : M.weightedDegree x≤M.markedDegree x+6-(M.D.card : ℤ) := by
  have each (y : V) (hy : y∈M.D) : M.A x y*M.δ y ≤ M.A x y+(M.δ y-1) := by
    have h := M.mark.mp hy
    rcases a_cases M.G x y with e|e <;> change a M.G x y*_ ≤ a M.G x y+_ <;> rw [e] <;> omega
  have eq := Finset.sum_le_sum each
  have total := M.sum_def.2
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at eq
  change (∑y∈M.D,M.A x y*M.δ y)≤(∑y∈M.D,M.A x y)+6-(M.D.card : ℤ)
  omega

theorem refined_leaf {x : V} (leaf : M.δ x=1) :
    15-2*(M.D.card : ℤ)+M.inside x ≤ (M.pure x).card := by
  have hx := M.mark.mpr (show 0<M.δ x by omega)
  have h := pure_refined M.G M.D hx
  change (M.G.degree x : ℤ) ≤ ((M.pure x).card : ℤ)+2*((M.D.card : ℤ)-1)-M.inside x at h
  change 14-(M.G.degree x : ℤ)=1 at leaf
  omega

theorem pure_three {x : V} (leaf : M.δ x=1) : 3≤(M.pure x).card := by
  have low := M.refined_leaf leaf
  have n := M.support_range
  have pos := M.inside_nonneg x
  omega

theorem outside_formula {x : V} (leaf : M.δ x=1) :
    (∑ y∈M.O,M.S x y)=14+M.weightedDegree x-M.inside x := by
  have split := M.split_O_D (M.S x)
  have row := M.row_budget x
  change (∑ y,M.S x y)=14*M.δ x+M.weightedDegree x at row
  change (∑ y∈M.O,M.S x y)+M.inside x=_ at split
  omega

theorem outside_leaf_min {x : V} (leaf : M.δ x=1) : 4≤∑ y∈M.O,M.S x y := by
  have pos := M.weighted_nonneg x
  have n := M.support_range
  have hx := M.mark.mpr (show 0<M.δ x by omega)
  have inner := M.inner_row_le hx
  change M.inside x≤2*((M.D.card : ℤ)-1) at inner
  rw [M.outside_formula leaf]
  omega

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

theorem partner_exists {x : V} (leaf : M.δ x=1) :
    ∃ w∈M.D, w≠x ∧ ∀ i∈M.pure x, M.signal x i w := by
  have seven := M.pure_three leaf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(M.pure x).card by omega)
  obtain ⟨w,iw⟩ := M.pure_signal leaf hi
  have all (j : V) (hj : j∈M.pure x) : M.signal x j w := by
    obtain ⟨v,jv⟩ := M.pure_signal leaf hj
    exact M.unique_signal leaf jv iw ▸ jv
  have markW : w∈M.D := by
    by_contra ordinary

    have ow : w∈M.O := Finset.mem_compl.mpr ordinary
    have eq := M.row_budget w
    change (∑ y,M.S w y)=14*M.δ w+M.weightedDegree w at eq
    have small := M.weighted_le w
    have cheap := M.ordinary.mp ow
    have ext := M.outside_formula leaf
    have low := M.refined_leaf leaf
    have dw := M.weighted_nonneg x
    have size := M.support_range
    have edgeSum := M.split_O_D (M.A w)
    change (∑ y∈M.O,M.A w y)+M.markedDegree w=_ at edgeSum
    rw [M.sum_neighbors,cheap] at edgeSum
    have hx := M.mark.mpr (show 0<M.δ x by omega)
    have outside := Finset.sum_le_sum (s := M.O) (fun _ oz => M.signal_bound hx iw oz)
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
end Conway690.Model

/- When all six marks have deficit one, pure neighbors determine a unique marked partner. The partner relation is a matching. A gap at an ordinary vertex means a promised slack unit is missing there. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

def mate (x : V) : V := if h : M.δ x=1 then Classical.choose (M.partner_exists h) else x

theorem mate_spec {x : V} (leaf : M.δ x=1) :
    M.mate x∈M.D ∧ M.mate x≠x ∧ ∀ i∈M.pure x, M.signal x i (M.mate x) := by
  simpa only [mate,dif_pos leaf] using (Classical.choose_spec (M.partner_exists leaf))

theorem mate_bound {x z : V} (leaf : M.δ x=1) (oz : z∈M.O) :
    M.S x z ≤ M.A (M.mate x) z := by
  have seven := M.pure_three leaf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(M.pure x).card by omega)
  exact M.signal_bound (M.mark.mpr (by omega)) ((M.mate_spec leaf).2.2 i hi) oz

theorem pure_subset {x : V} : M.pure x ⊆ M.O := fun _ hi => (M.pure_char hi).2.1


theorem mate_reciprocal {x : V} (lx : M.δ x=1) (lw : M.δ (M.mate x)=1) :
    M.mate (M.mate x)=x := by
  have hx := M.mark.mpr (show 0<M.δ x by omega)
  have positive := M.pure_three lx
  have positiveW := M.pure_three lw
  obtain ⟨i,pi⟩ := Finset.card_pos.mp (show 0<(M.pure x).card by omega)
  obtain ⟨j,pj⟩ := Finset.card_pos.mp (show 0<(M.pure (M.mate x)).card by omega)
  obtain ⟨_,oj,only⟩ := M.pure_char pj
  have sig := (M.mate_spec lw).2.2 j pj
  have mmark := (M.mate_spec lw).1
  have zero : ∑ h∈M.O,M.A i h*M.S h j=0 := by
    apply Finset.sum_eq_zero
    intro h oh
    have sep : h≠M.mate (M.mate x) := fun e => (Finset.mem_compl.mp oh) (e.symm ▸ mmark)
    rw [show M.S h j=M.S j h from s_symm M.G h j,sig.2]
    simp [hit,sep]
  have eq := M.signal_ordinary hx ((M.mate_spec lx).2.2 i pi) oj
  rw [zero,add_zero,show M.S x j=M.S j x from s_symm M.G x j,sig.2,
    show M.A (M.mate x) j=M.A j (M.mate x) from a_symm M.G _ _,only _ (M.mate_spec lx).1,hit_self] at eq
  by_contra ne
  simp [hit,Ne.symm ne] at eq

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


theorem six_leaf (six : M.D.card=6) {x : V} (hx : x∈M.D) : M.δ x=1 := by
  have lower (z : V) : 0≤M.δ z-(if z∈M.D then 1 else 0) := by
    by_cases hz : z∈M.D
    · rw [if_pos hz]; have := M.mark.mp hz; omega
    · rw [if_neg hz,sub_zero]; exact M.nonneg z
  have sum : ∑ z, (M.δ z-(if z∈M.D then 1 else 0))=0 := by
    have nn := Finset.sum_nonneg (s := Finset.univ) (fun w _ => lower w)
    have limit := M.total.2
    change (∑ z,M.δ z)≤6 at limit
    rw [Finset.sum_sub_distrib,Finset.sum_boole] at nn ⊢
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,six] at nn ⊢
    omega
  have e := zero_entries lower sum x
  rw [if_pos hx] at e
  omega

def markedNeighbors (z : V) : Finset V := M.D.filter (M.G.Adj z)

theorem marked_count (z : V) : ∑ x∈M.D,M.A z x=((M.markedNeighbors z).card : ℤ) := by
  simp [A,a,Finset.sum_boole,markedNeighbors]

theorem six_budget (six : M.D.card=6) {z : V} (oz : z∈M.O) :
    (∑ h,M.S z h)=((M.markedNeighbors z).card : ℤ) := by
  rw [M.row_budget,M.ordinary.mp oz,mul_zero,zero_add,← M.marked_count]
  exact Finset.sum_congr rfl (fun h hh => by rw [M.six_leaf six hh,mul_one])


theorem six_weighted (six : M.D.card=6) (x : V) : M.weightedDegree x=M.markedDegree x :=
  Finset.sum_congr rfl (fun y hy => by rw [M.six_leaf six hy,mul_one])

abbrev gap (x z : V) : ℤ := M.A (M.mate x) z-M.S x z
abbrev gapSum (x : V) : ℤ := ∑ z∈M.O,M.gap x z
abbrev residual (z : V) : ℤ := ∑ h∈M.O,M.S h z
def bad : Finset V := M.O.filter (fun z => 0<M.residual z)

theorem gap_nonneg {x z : V} (leaf : M.δ x=1) (oz : z∈M.O) : 0≤M.gap x z :=
  sub_nonneg.mpr (M.mate_bound leaf oz)

theorem six_pure (six : M.D.card=6) {x : V} (leaf : M.δ x=1) :
    4+M.markedDegree x+M.markedDegree (M.mate x)+M.gapSum x ≤ (M.pure x).card := by
  have ext := M.outside_formula leaf
  rw [M.six_weighted six] at ext
  have low := M.refined_leaf leaf
  rw [six] at low
  have split := M.split_O_D (M.A (M.mate x))
  change (∑ y∈M.O,M.A (M.mate x) y)+M.markedDegree (M.mate x)=_ at split
  rw [M.sum_neighbors,M.six_leaf six (M.mate_spec leaf).1] at split
  change _+∑ z∈M.O,(M.A (M.mate x) z-M.S x z)≤_
  rw [Finset.sum_sub_distrib]
  omega

theorem residual_eq (six : M.D.card=6) {z : V} (oz : z∈M.O) :
    M.residual z=∑ x∈M.D,M.gap x z := by
  have lands (x : V) (hx : x∈M.D) : M.mate x∈M.D := (M.mate_spec (M.six_leaf six hx)).1
  have twice (x : V) (hx : x∈M.D) : M.mate (M.mate x)=x :=
    M.mate_reciprocal (M.six_leaf six hx) (M.six_leaf six (lands x hx))
  have perm : (∑ x∈M.D,M.A (M.mate x) z)=∑ x∈M.D,M.A x z :=
    Finset.sum_nbij' M.mate M.mate lands lands twice twice (fun _ _ => rfl)
  have split := M.split_O_D (fun h => M.S h z)
  have sym (w : V) : M.S w z=M.S z w := s_symm M.G w z
  have col : (∑h,M.S h z)=∑h,M.S z h := Finset.sum_congr rfl (fun h _ => sym h)
  rw [col,M.row_budget,M.ordinary.mp oz,mul_zero,zero_add] at split
  change M.residual z+(∑h∈M.D,M.S h z)=M.weightedDegree z at split
  rw [M.six_weighted six] at split
  have mirror : (∑x∈M.D,M.A x z)=M.markedDegree z :=
    Finset.sum_congr rfl (fun x _ => a_symm M.G x z)
  change M.residual z=∑x∈M.D,(M.A (M.mate x) z-M.S x z)
  rw [Finset.sum_sub_distrib,perm,mirror]
  omega

theorem has_gap (six : M.D.card=6) {z : V} (bz : z∈M.bad) :
    ∃ x∈M.D,M.gap x z=1 := by
  obtain ⟨oz,pos⟩ := Finset.mem_filter.mp bz
  rw [M.residual_eq six oz] at pos
  by_contra! no
  have nonpos : ∑ x∈M.D,M.gap x z ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have n := no x hx
    have a1 := M.ale (M.mate x) z
    have s0 := M.sne x z
    change M.A (M.mate x) z-M.S x z≠1 at n
    change M.A (M.mate x) z-M.S x z≤0
    omega
  omega

theorem gap_bounds (six : M.D.card=6) {x z : V} (hx : x∈M.D) (oz : z∈M.O)
    (unit : M.gap x z=1) :
    5≤(M.pure x).card ∧ ((M.pure x).card : ℤ)≤2*M.residual z := by
  have leaf := M.six_leaf six hx
  have min := M.six_pure six leaf
  have sub := Finset.single_le_sum (s := M.O) (f := M.gap x) (fun t ot => M.gap_nonneg leaf ot) oz
  change M.gap x z≤M.gapSum x at sub
  have dx := M.marked_nonneg x
  have dw := M.marked_nonneg (M.mate x)
  have cover := M.signal_cover leaf oz
  change ((M.pure x).card : ℤ)*M.gap x z≤2*M.residual z at cover
  rw [unit,mul_one] at cover
  exact ⟨by omega,cover⟩

theorem bad_min (six : M.D.card=6) {z : V} (bz : z∈M.bad) :
    3≤M.residual z ∧ 3≤(M.markedNeighbors z).card := by
  have oz := (Finset.mem_filter.mp bz).1
  obtain ⟨x,hx,g⟩ := M.has_gap six bz
  have lower := M.gap_bounds six hx oz g
  have b := M.six_budget six oz
  have r := M.residual_le_row (z := z)
  change M.residual z≤_ at r
  omega

end
end Conway690.Model

/- A positive ordinary residual in the six-mark case forces exactly three marked neighbors and exactly three units of residual slack. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem marked_subset (z : V) : M.markedNeighbors z⊆M.D := Finset.filter_subset _ _

theorem common_marks (h z : V) : ((M.markedNeighbors h ∩ M.markedNeighbors z).card : ℤ)≤M.C h z := by
  have sub : M.markedNeighbors h ∩ M.markedNeighbors z ⊆ M.G.neighborFinset h ∩ M.G.neighborFinset z := by
    intro t ht
    obtain ⟨hl,zl⟩ := Finset.mem_inter.mp ht
    exact Finset.mem_inter.mpr ⟨(M.G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hl).2,
      (M.G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp zl).2⟩
  rw [← show ((M.G.neighborFinset h ∩ M.G.neighborFinset z).card : ℤ)=M.C h z from common_finset M.G h z]
  exact_mod_cast Finset.card_le_card sub

theorem bad_partner (six : M.D.card=6) {h z : V} (oh : h∈M.O) (oz : z∈M.O)
    (pos : 0<M.S h z) :
    h∈M.bad ∧ 3≤(M.markedNeighbors h).card ∧ M.C h z≤1 ∧
    (M.markedNeighbors h∩M.markedNeighbors z).card≤1 := by
  have single := Finset.single_le_sum (s := M.O) (f := fun t => M.S t h) (fun t _ => M.sne t h) oz
  change M.S z h≤M.residual h at single
  rw [show M.S z h=M.S h z from s_symm M.G z h] at single
  have bad : h∈M.bad := Finset.mem_filter.mpr ⟨oh,by omega⟩
  have ne : h≠z := by rintro rfl; have zero : M.S h h=0 := s_diag M.G h; omega
  have off := s_off M.G ne
  change M.S h z=2-M.C h z-M.A h z at off
  have nonneg := M.anonneg h z
  have common := M.common_marks h z
  exact ⟨bad,(M.bad_min six bad).2,by omega,by omega⟩

theorem union_marks (h z : V) : (M.markedNeighbors h∪M.markedNeighbors z).card≤M.D.card :=
  Finset.card_le_card (Finset.union_subset (M.marked_subset h) (M.marked_subset z))

theorem bad_size (six : M.D.card=6) {z : V} (bz : z∈M.bad) :
    (M.markedNeighbors z).card=3 ∧ M.residual z=3 := by
  have oz := (Finset.mem_filter.mp bz).1
  have zmin := M.bad_min six bz
  have upper := M.residual_le_row (z := z)
  change M.residual z≤_ at upper
  rw [M.six_budget six oz] at upper
  have notFive : (M.markedNeighbors z).card<5 := by
    by_contra! many
    have zero : M.residual z=0 := by
      apply Finset.sum_eq_zero
      intro h oh
      have hn := M.sne h z
      by_contra ne
      have info := M.bad_partner six oh oz (show 0<M.S h z by omega)
      have cover := M.union_marks h z
      have count := Finset.card_union_add_card_inter (M.markedNeighbors h) (M.markedNeighbors z)
      omega
    omega
  by_contra! contrary
  have four : (M.markedNeighbors z).card=4 := by omega
  let outside := M.D \ M.markedNeighbors z
  have two : outside.card=2 := by simp [outside,Finset.card_sdiff_of_subset (M.marked_subset z),six,four]
  obtain ⟨u,v,uv,out⟩ := Finset.card_eq_two.mp two
  have points (h : V) (oh : h∈M.O) (pos : 0<M.S h z) :
      u∈M.markedNeighbors h ∧ v∈M.markedNeighbors h ∧ M.S h z≤1 := by
    have info := M.bad_partner six oh oz pos
    have cover := M.union_marks h z
    have un := Finset.card_union_add_card_inter (M.markedNeighbors h) (M.markedNeighbors z)
    have align : (M.markedNeighbors h∩M.markedNeighbors z).card=1 := by omega
    have off : h≠z := by rintro rfl; have := s_diag M.G h; change M.S h h=0 at this; omega
    have comm := M.common_marks h z
    have val := s_off M.G off
    change M.S h z=2-M.C h z-M.A h z at val
    have a0 := M.anonneg h z
    have counts := Finset.card_sdiff_add_card_inter (M.markedNeighbors h) (M.markedNeighbors z)
    have sub : M.markedNeighbors h \ M.markedNeighbors z ⊆ outside :=
      fun t ht => Finset.mem_sdiff.mpr ⟨M.marked_subset h (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have within : outside ⊆ M.markedNeighbors h := eq ▸ Finset.sdiff_subset
    have mu : u∈outside := out ▸ (by simp)
    have mv : v∈outside := out ▸ (by simp)
    exact ⟨within mu,within mv,by omega⟩
  have bound (q : V) (which : q=u ∨ q=v) (h : V) (oh : h∈M.O) : M.S h z≤M.A q h := by
    by_cases pos : 0<M.S h z
    · obtain ⟨hu,hv,limit⟩ := points h oh pos
      have hq : q∈M.markedNeighbors h := which.elim (fun e => e ▸ hu) (fun e => e ▸ hv)
      have adj := (Finset.mem_filter.mp hq).2.symm
      rw [show M.A q h=1 by simp [A,a,adj]]
      exact limit
    · have n := M.anonneg q h; omega
  have residual := M.common_bound (fun h => M.S h z) (bound u (Or.inl rfl)) (bound v (Or.inr rfl))
  change M.residual z≤M.C u v at residual
  have cap := M.cap2 uv
  omega

end
end Conway690.Model

/- Commutation at ordinary vertices with zero residual controls the size of the exceptional set. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem resid_nonneg (z : V) : 0≤M.residual z := Finset.sum_nonneg (fun h _ => M.sne h z)

theorem gap_at_most {x z : V} (_hx : M.δ x=1) (_oz : z∈M.O) : M.gap x z≤1 := by
  have a1 := M.ale (M.mate x) z
  have sn := M.sne x z
  change M.A (M.mate x) z-M.S x z≤1
  omega

theorem one_bad (six : M.D.card=6) {x z : V} (hx : x∈M.D) (oz : z∈M.O) (g : M.gap x z=1) :
    z∈M.bad := by
  have single := Finset.single_le_sum (s := M.D) (f := fun t => M.gap t z)
    (fun t ht => M.gap_nonneg (M.six_leaf six ht) oz) hx
  rw [← M.residual_eq six oz,g] at single
  exact Finset.mem_filter.mpr ⟨oz,by omega⟩

theorem gapSum_two (six : M.D.card=6) {x : V} (hx : x∈M.D) : M.gapSum x≤2 := by
  have leaf := M.six_leaf six hx
  by_contra! high
  obtain ⟨z,oz,unit⟩ : ∃ z∈M.O,M.gap x z=1 := by
    by_contra! none
    have n := Finset.sum_nonpos (s := M.O) (f := M.gap x) (fun z oz => by
      have := none z oz; have := M.gap_at_most leaf oz; omega)
    change M.gapSum x≤0 at n
    omega
  have bad := M.one_bad six hx oz unit
  have three := (M.bad_size six bad).2
  have le := (M.gap_bounds six hx oz unit).2
  have large := M.six_pure six leaf
  have a := M.marked_nonneg x
  have w := M.marked_nonneg (M.mate x)
  omega

theorem bad_four (six : M.D.card=6) : M.bad.card≤4 := by
  have sub : M.bad⊆M.O := Finset.filter_subset _ _
  have less := Finset.sum_le_sum_of_subset_of_nonneg (f := M.residual) sub (fun t _ _ => M.resid_nonneg t)
  have lhs : (∑ z∈M.bad,M.residual z)=3*(M.bad.card : ℤ) := by
    rw [Finset.sum_congr rfl (fun z bz => (M.bad_size six bz).2)]
    simp [mul_comm]
  have rhs : (∑ z∈M.O,M.residual z)=∑ x∈M.D,M.gapSum x := by
    rw [Finset.sum_congr rfl (fun z oz => M.residual_eq six oz),Finset.sum_comm]
  have cap := Finset.sum_le_sum (s := M.D) (fun _ hx => M.gapSum_two six hx)
  simp only [Finset.sum_const,six,nsmul_eq_mul] at cap
  omega

theorem good_values (six : M.D.card=6) {i : V} (oi : i∈M.O) (good : i∉M.bad) :
    (∀ t∈M.O,M.S i t=0) ∧ (∀ x∈M.D,M.S i x=M.A (M.mate x) i) := by
  have rzero : M.residual i=0 := by
    have n := M.resid_nonneg i
    by_contra ne
    exact good (Finset.mem_filter.mpr ⟨oi,by omega⟩)
  refine ⟨?_,?_⟩
  · intro t ot
    rw [show M.S i t=M.S t i from s_symm M.G i t]
    exact zero_on (fun t (_ : t∈M.O) => M.sne t i) rzero ot
  · intro x hx
    have sum := (M.residual_eq six oi).symm.trans rzero
    have gap := zero_on (fun y hy => M.gap_nonneg (M.six_leaf six hy) oi) sum hx
    change M.A (M.mate x) i-M.S x i=0 at gap
    rw [show M.S i x=M.S x i from s_symm M.G i x]
    omega

theorem permute (six : M.D.card=6) (f : V→ℤ) : (∑ x∈M.D,f (M.mate x))=∑ x∈M.D,f x := by
  have lands (x : V) (hx : x∈M.D) := (M.mate_spec (M.six_leaf six hx)).1
  have twice (x : V) (hx : x∈M.D) :=
    M.mate_reciprocal (M.six_leaf six hx) (M.six_leaf six (lands x hx))
  exact Finset.sum_nbij' M.mate M.mate lands lands twice twice (fun _ _ => rfl)

theorem good_commute (six : M.D.card=6) {i z : V} (oi : i∈M.O) (good : i∉M.bad) (oz : z∈M.O) :
    (∑ h∈M.O,M.A i h*M.S h z) = ∑ x∈M.D,M.A i x*M.gap x z := by
  obtain ⟨zeros,exactAt⟩ := M.good_values six oi good
  have eq := commutator 14 M.G i z
  change (∑ h,M.A i h*T 14 M.G h z)-(∑ h,T 14 M.G i h*M.A h z)=2*(M.δ z-M.δ i) at eq
  simp_rw [M.T_ordinary_left oi,M.T_ordinary_right oz] at eq
  have outer : (∑ h∈M.O,M.S i h*M.A h z)=0 := Finset.sum_eq_zero (fun h oh => by rw [zeros h oh,zero_mul])
  have swap : (∑ x∈M.D,M.S i x*M.A x z)=∑ x∈M.D,M.A i x*M.A (M.mate x) z := by
    rw [← M.permute six (fun x => M.A i x*M.A (M.mate x) z)]
    apply Finset.sum_congr rfl
    intro x hx
    have leaf := M.six_leaf six hx
    have twice := M.mate_reciprocal leaf (M.six_leaf six (M.mate_spec leaf).1)
    rw [twice,exactAt x hx,show M.A (M.mate x) i=M.A i (M.mate x) from a_symm M.G _ _]
  rw [← M.split_O_D (fun h => M.A i h*M.S h z),← M.split_O_D (fun h => M.S i h*M.A h z),
    outer,swap,M.ordinary.mp oi,M.ordinary.mp oz] at eq
  change _=∑ x∈M.D,M.A i x*(M.A (M.mate x) z-M.S x z)
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  omega

end
end Conway690.Model

/- Each vertex in the exceptional set would have at least eight ordinary neighbors outside it. Three marked vertices could cover at most six of them, so the set is empty. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

def goodNeighbors (h : V) : Finset V := (M.G.neighborFinset h).filter (fun i => i∈M.O ∧ i∉M.bad)

theorem many_good (six : M.D.card=6) {h : V} (bh : h∈M.bad) : 8≤(M.goodNeighbors h).card := by
  have oh := (Finset.mem_filter.mp bh).1
  have deg := M.ordinary.mp oh
  change 14-(M.G.degree h : ℤ)=0 at deg
  have sub : M.G.neighborFinset h⊆(M.goodNeighbors h∪M.markedNeighbors h)∪M.bad.erase h := by
    intro i hi
    have adj := (M.G.mem_neighborFinset h i).mp hi
    by_cases marked : i∈M.D
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨marked,adj⟩))
    by_cases bad : i∈M.bad
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨Ne.symm adj.ne,bad⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,Finset.mem_compl.mpr marked,bad⟩))
  have a := Finset.card_le_card sub
  have b := Finset.card_union_le (M.goodNeighbors h∪M.markedNeighbors h) (M.bad.erase h)
  have c := Finset.card_union_le (M.goodNeighbors h) (M.markedNeighbors h)
  have d := Finset.card_erase_add_one bh
  have marks := (M.bad_size six bh).1
  have rare := M.bad_four six
  rw [M.G.card_neighborFinset_eq_degree] at a
  omega

theorem few_good (six : M.D.card=6) {h z : V} (oh : h∈M.O) (oz : z∈M.O) (pos : 0<M.S h z) :
    ((M.goodNeighbors h).card : ℤ)≤2*M.residual z := by
  have cover (i : V) (gi : i∈M.goodNeighbors h) : 1≤∑ x∈M.D,M.A i x*M.gap x z := by
    obtain ⟨hi,oi,good⟩ := Finset.mem_filter.mp gi
    have ih := ((M.G.mem_neighborFinset h i).mp hi).symm
    have sub := Finset.single_le_sum (s := M.O) (f := fun t => M.A i t*M.S t z)
      (fun t _ => mul_nonneg (M.anonneg i t) (M.sne t z)) oh
    rw [show M.A i h=1 by simp [A,a,ih],one_mul,M.good_commute six oi good oz] at sub
    omega
  have common (x : V) (hx : x∈M.D) : (∑ i∈M.goodNeighbors h,M.A i x)≤2 := by
    have flip (i : V) (hi : i∈M.goodNeighbors h) : M.A i x=M.A h i*M.A x i := by
      have ad := (M.G.mem_neighborFinset h i).mp (Finset.mem_filter.mp hi).1
      rw [show M.A h i=1 by simp [A,a,ad],one_mul]
      exact a_symm M.G i x
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => M.A h i*M.A x i)
      (Finset.subset_univ (M.goodNeighbors h)) (fun i _ _ => mul_nonneg (M.anonneg h i) (M.anonneg x i))
    have sep : h≠x := fun e => (Finset.mem_compl.mp oh) (e.symm ▸ hx)
    rw [Finset.sum_congr rfl flip]
    exact sub.trans ((c_eq M.G h x).ge.trans (M.cap2 sep))
  calc _ = ∑ _i∈M.goodNeighbors h,(1:ℤ) := by simp
       _ ≤ ∑ i∈M.goodNeighbors h,∑ x∈M.D,M.A i x*M.gap x z := Finset.sum_le_sum cover
       _ = ∑ x∈M.D,(∑ i∈M.goodNeighbors h,M.A i x)*M.gap x z := by
         rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
       _ ≤ ∑ x∈M.D,2*M.gap x z := Finset.sum_le_sum (fun x hx =>
         mul_le_mul_of_nonneg_right (common x hx) (M.gap_nonneg (M.six_leaf six hx) oz))
       _ = _ := by rw [←Finset.mul_sum,←M.residual_eq six oz]

theorem six_good (six : M.D.card=6) (z : V) : z∉M.bad := by
  intro bz
  obtain ⟨oz,pos⟩ := Finset.mem_filter.mp bz
  obtain ⟨h,oh,sl⟩ : ∃ h∈M.O,0<M.S h z := by
    by_contra! none
    have lim := Finset.sum_nonpos none
    change M.residual z≤0 at lim
    omega
  have bh := (M.bad_partner six oh oz sl).1
  have many := M.many_good six bh
  have few := M.few_good six oh oz sl
  have rz := (M.bad_size six bz).2
  omega

end
end Conway690.Model

/- When a deficient vertex has more than one missing edge, its pure neighbors each carry a vector of slack units. Distinct vectors would have too little overlap among their neighborhoods to account for the required row sum. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem mark_size {x : V} (hx : x∈M.D) : M.δ x+(M.D.card : ℤ)≤7 := by
  have sub : ∑ _t∈M.D.erase x,(1:ℤ) ≤ ∑ t∈M.D.erase x,M.δ t := by
    apply Finset.sum_le_sum
    intro t ht
    have h := M.mark.mp (Finset.mem_of_mem_erase ht); omega
  have eq := Finset.sum_erase_add M.D M.δ hx
  have total := M.sum_def.2
  have card := Finset.card_erase_add_one hx
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at sub
  omega

theorem pure_bound {x : V} (hx : x∈M.D) :
    16-M.δ x-2*(M.D.card : ℤ)+M.inside x≤(M.pure x).card := by
  have cover := pure_refined M.G M.D hx
  change (M.G.degree x : ℤ)≤((M.pure x).card : ℤ)+2*((M.D.card : ℤ)-1)-M.inside x at cover
  change 16-(14-(M.G.degree x : ℤ))-2*(M.D.card : ℤ)+M.inside x≤_
  omega

theorem has_pure {x : V} (hx : x∈M.D) : ∃ i,i∈M.pure x := by
  have lower := M.pure_bound hx
  have size := M.mark_size hx
  have nonneg := M.inside_nonneg x
  have n := M.support_range
  exact Finset.card_pos.mp (by omega)

abbrev sight (f : V→ℤ) (z : V) : ℤ := ∑ w,f w*M.A w z

theorem pure_mass {x i : V} (hx : x∈M.D) (pi : i∈M.pure x) : ∑ t,M.S i t=M.δ x := by
  obtain ⟨_,oi,only⟩ := M.pure_char pi
  rw [M.row_budget,M.ordinary.mp oi,mul_zero,zero_add]
  calc _ = ∑ t∈M.D,hit x t*M.δ t := Finset.sum_congr rfl (fun t ht => by rw [only t ht])
       _ = _ := by simp [hit,ite_mul,hx]

theorem pure_comm {x i : V} (hx : x∈M.D) (pi : i∈M.pure x) (j : V) :
    T 14 M.G x j+(∑ h∈M.O,M.A i h*M.S h j)=M.sight (M.S i) j+2*M.δ j := by
  obtain ⟨_,oi,only⟩ := M.pure_char pi
  have eq := commutator 14 M.G i j
  change (∑ h,M.A i h*T 14 M.G h j)-(∑ h,T 14 M.G i h*M.A h j)=2*(M.δ j-M.δ i) at eq
  simp_rw [M.T_ordinary_left oi] at eq
  have inner : (∑ h∈M.D,M.A i h*T 14 M.G h j)=T 14 M.G x j := by
    calc _ = ∑ h∈M.D,hit x h*T 14 M.G h j := Finset.sum_congr rfl (fun h hh => by rw [only h hh])
         _ = _ := by simp [hit,ite_mul,hx]
  have outer : (∑ h∈M.O,M.A i h*T 14 M.G h j)=∑ h∈M.O,M.A i h*M.S h j :=
    Finset.sum_congr rfl (fun h oh => by rw [M.T_ordinary_left oh])
  rw [M.ordinary.mp oi,← M.split_O_D (fun h => M.A i h*T 14 M.G h j),inner,outer] at eq
  change T 14 M.G x j+_=(∑ h,M.S i h*M.A h j)+2*M.δ j
  omega

theorem pure_out {x i z : V} (hx : x∈M.D) (pi : i∈M.pure x) (oz : z∈M.O) :
    M.S x z+(∑ h∈M.O,M.A i h*M.S h z)=M.sight (M.S i) z := by
  have eq := M.pure_comm hx pi z
  rwa [M.T_ordinary_right oz,M.ordinary.mp oz,mul_zero,add_zero] at eq

theorem pure_dominates {x i z : V} (hx : x∈M.D) (pi : i∈M.pure x) (oz : z∈M.O) :
    M.S x z≤M.sight (M.S i) z := by
  have eq := M.pure_out hx pi oz
  have p := Finset.sum_nonneg (s := M.O) (fun h _ => mul_nonneg (M.anonneg i h) (M.sne h z))
  omega

theorem sight_nonneg {f : V→ℤ} (p : ∀ t,0≤f t) (z : V) : 0≤M.sight f z :=
  Finset.sum_nonneg (fun t _ => mul_nonneg (p t) (M.anonneg t z))

theorem sight_sub (f g : V→ℤ) (z : V) : M.sight (fun t => f t-g t) z=M.sight f z-M.sight g z := by
  simp [sight,sub_mul,Finset.sum_sub_distrib]

theorem sight_total {f : V→ℤ} (p : ∀ t,0≤f t) : (∑ z,M.sight f z)≤14*(∑ t,f t) := by
  change (∑ z,∑ t,f t*M.A t z)≤_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [←Finset.mul_sum,M.sum_neighbors,mul_comm 14]
  exact mul_le_mul_of_nonneg_left (by have h : 0≤M.δ t := M.nonneg t; omega) (p t)

theorem sight_product {f g : V→ℤ} (pf : ∀t,0≤f t) (pg : ∀t,0≤g t) (sep : ∀t,f t*g t=0) :
    (∑ z,M.sight f z*M.sight g z)≤2*(∑ t,f t)*(∑ t,g t) := by
  have expand (z : V) : M.sight f z*M.sight g z =
      ∑ i,∑ j,(f i*g j)*(M.A i z*M.A j z) := by
    unfold sight
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  calc _ = ∑ z,∑ i,∑ j,(f i*g j)*(M.A i z*M.A j z) := Finset.sum_congr rfl (fun z _ => expand z)
       _ = ∑ i,∑ z,∑ j,(f i*g j)*(M.A i z*M.A j z) := Finset.sum_comm
       _ = ∑ i,∑ j,∑ z,(f i*g j)*(M.A i z*M.A j z) := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
       _ = ∑ i,∑ j,(f i*g j)*M.C i j := by simp_rw [← Finset.mul_sum,← c_eq]
       _ ≤ ∑ i,∑ j,(f i*g j)*2 := by
         apply Finset.sum_le_sum
         intro i _
         apply Finset.sum_le_sum
         intro j _
         by_cases e : i=j
         · subst j; rw [sep i,zero_mul,zero_mul]
         · exact mul_le_mul_of_nonneg_left (M.cap2 e) (mul_nonneg (pf i) (pg j))
       _ = _ := by simp_rw [←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul]; ring

theorem pure_profiles_agree {x i j : V} (hx : x∈M.D) (pi : i∈M.pure x) (pj : j∈M.pure x) :
    ∀ w,M.S i w=M.S j w := by
  let m := fun w => min (M.S i w) (M.S j w)
  let f := fun w => M.S i w-m w
  let g := fun w => M.S j w-m w
  let l := M.δ x-∑ w,m w
  have pm (w : V) : 0 ≤ m w := le_min (M.sne i w) (M.sne j w)
  have pf (w : V) : 0≤f w := sub_nonneg.mpr (min_le_left _ _)
  have pg (w : V) : 0≤g w := sub_nonneg.mpr (min_le_right _ _)
  have sep (w : V) : f w*g w=0 := by
    rcases le_total (M.S i w) (M.S j w) with e|e
    · simp [f,g,m,min_eq_left e]
    · simp [f,g,m,min_eq_right e]
  have mf : (∑ w,f w)=l := by simp [f,l,Finset.sum_sub_distrib,M.pure_mass hx pi]
  have mg : (∑ w,g w)=l := by simp [g,l,Finset.sum_sub_distrib,M.pure_mass hx pj]
  have lo := Finset.sum_nonneg (s := Finset.univ) (fun w _ => pf w)
  have spos := Finset.sum_nonneg (s := Finset.univ) (fun w _ => pm w)
  have size := M.mark_size hx
  have n := M.support_range
  have dlow : 0≤l := mf ▸ lo
  have dhi : l≤6 := by dsimp [l]; omega
  have no : l=0 := by
    by_contra nonzero
    have bounds (z : V) (oz : z∈M.O) : M.S x z≤M.sight m z+M.sight f z*M.sight g z := by
      have r := M.pure_dominates hx pi oz
      have s := M.pure_dominates hx pj oz
      have ef : M.sight f z=M.sight (M.S i) z-M.sight m z := M.sight_sub _ _ z
      have eg : M.sight g z=M.sight (M.S j) z-M.sight m z := M.sight_sub _ _ z
      by_cases zero : M.sight g z=0
      · rw [zero,mul_zero,add_zero]; omega
      · have gn := M.sight_nonneg pg z
        have le := mul_le_mul_of_nonneg_left (show 1≤M.sight g z by omega) (M.sight_nonneg pf z)
        rw [mul_one] at le; omega
    have dom := Finset.sum_le_sum bounds
    have full := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => M.sight m z+M.sight f z*M.sight g z)
      (Finset.subset_univ M.O) (fun z _ _ => add_nonneg (M.sight_nonneg pm z)
        (mul_nonneg (M.sight_nonneg pf z) (M.sight_nonneg pg z)))
    have lim := dom.trans full
    rw [Finset.sum_add_distrib] at lim
    have base := M.sight_total pm
    have prod := M.sight_product pf pg sep
    rw [mf,mg] at prod
    have ext := M.split_O_D (M.S x)
    have inside := M.inner_row_le hx
    have row := M.row_budget x
    change (∑ y,M.S x y)=14*M.δ x+M.weightedDegree x at row
    have w0 := M.weighted_nonneg x
    have bal : l=M.δ x-∑ w,m w := rfl
    have N : (M.D.card : ℤ)≤6 := by exact_mod_cast n.2
    have lf : 0≤(l-1)*(6-l) := mul_nonneg (by omega) (by omega)
    nlinarith only [lim,base,prod,ext,inside,row,w0,bal,N,lf]
  intro w
  have fw := zero_entries pf (mf.trans no) w
  have gw := zero_entries pg (mg.trans no) w
  change M.S i w-m w=0 at fw
  change M.S j w-m w=0 at gw
  omega

end
end Conway690.Model

/- The common vector determines a symmetric weight on pairs of deficient vertices. All its positive entries lie among the marks. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

def pivot (x : V) : V := if hx : x∈M.D then Classical.choose (M.has_pure hx) else x

theorem pivot_pure {x : V} (hx : x∈M.D) : M.pivot x∈M.pure x := by
  simpa only [pivot,dif_pos hx] using Classical.choose_spec (M.has_pure hx)

def F (x w : V) : ℤ := if x∈M.D then M.S (M.pivot x) w else 0

theorem F_at {x i : V} (hx : x∈M.D) (pi : i∈M.pure x) (w : V) : M.F x w=M.S i w := by
  rw [F,if_pos hx]
  exact M.pure_profiles_agree hx (M.pivot_pure hx) pi w

theorem Fpos (x w : V) : 0≤M.F x w := by unfold F; split <;> first | exact M.sne _ _ | decide

theorem Fmass {x : V} (hx : x∈M.D) : ∑ w,M.F x w=M.δ x := by
  simp only [F,if_pos hx]; exact M.pure_mass hx (M.pivot_pure hx)

theorem F_comm {x i : V} (hx : x∈M.D) (pi : i∈M.pure x) (j : V) :
    T 14 M.G x j+(∑ h∈M.O,M.A i h*M.S h j)=M.sight (M.F x) j+2*M.δ j := by
  have profiles : M.F x=M.S i := funext (M.F_at hx pi)
  rw [profiles]
  exact M.pure_comm hx pi j

abbrev profileGap (x z : V) : ℤ := M.sight (M.F x) z-M.S x z
abbrev profileLoss (x : V) : ℤ := ∑ z∈M.O,M.profileGap x z

theorem profile_gap_comm {x i z : V} (hx : x∈M.D) (pi : i∈M.pure x) (oz : z∈M.O) :
    M.profileGap x z=∑ h∈M.O,M.A i h*M.S h z := by
  have eq := M.F_comm hx pi z
  rw [M.T_ordinary_right oz,M.ordinary.mp oz,mul_zero,add_zero] at eq
  change M.sight (M.F x) z-M.S x z=_
  omega

theorem pg_nonneg {x z : V} (hx : x∈M.D) (oz : z∈M.O) : 0≤M.profileGap x z := by
  rw [M.profile_gap_comm hx (M.pivot_pure hx) oz]
  exact Finset.sum_nonneg (fun h _ => mul_nonneg (M.anonneg _ h) (M.sne h z))

theorem loss_nonneg {x : V} (hx : x∈M.D) : 0≤M.profileLoss x :=
  Finset.sum_nonneg (fun _ oz => M.pg_nonneg hx oz)

theorem exterior_neighbors (w : V) : (∑ z∈M.O,M.A w z)=14-(M.δ w+M.markedDegree w) := by
  have s := M.split_O_D (M.A w)
  rw [M.sum_neighbors] at s
  change (∑ z∈M.O,M.A w z)+M.markedDegree w=_ at s
  omega

theorem sight_outside (f : V→ℤ) : (∑ z∈M.O,M.sight f z)=14*(∑w,f w)-∑w,f w*(M.δ w+M.markedDegree w) := by
  change (∑ z∈M.O,∑ w,f w*M.A w z)=_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,M.exterior_neighbors,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

theorem internal_weights {x : V} (hx : x∈M.D) :
    M.inside x=M.weightedDegree x+(∑ w,M.F x w*(M.δ w+M.markedDegree w))+M.profileLoss x := by
  have split := M.split_O_D (M.S x)
  rw [M.row_budget] at split
  change (∑ z∈M.O,M.S x z)+M.inside x=14*M.δ x+M.weightedDegree x at split
  have loss : M.profileLoss x=(∑z∈M.O,M.sight (M.F x) z)-(∑z∈M.O,M.S x z) := Finset.sum_sub_distrib _ _
  rw [M.sight_outside,M.Fmass hx] at loss
  omega

theorem F_out {x w : V} (hx : x∈M.D) (ow : w∈M.O) : M.F x w=0 := by
  by_contra ne
  have fn := M.Fpos x w
  have unit : 1≤M.F x w := by omega
  have each (i : V) (pi : i∈M.pure x) : (1:ℤ)≤M.S w i := by
    rw [show M.S w i=M.S i w from s_symm M.G w i,←M.F_at hx pi]; exact unit
  have supply := Finset.sum_le_sum each
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at supply
  have full := Finset.sum_le_sum_of_subset_of_nonneg (f := M.S w) (Finset.subset_univ (M.pure x))
    (fun i _ _ => M.sne w i)
  have row := M.row_budget w
  change (∑i,M.S w i)=14*M.δ w+M.weightedDegree w at row
  have dw := M.ordinary.mp ow
  have cap := M.weighted_le w
  have single := Finset.single_le_sum (s := Finset.univ) (f := fun t => M.F x t*(M.δ t+M.markedDegree t))
    (fun t _ => mul_nonneg (M.Fpos x t) (add_nonneg (M.nonneg t) (M.marked_nonneg t))) (Finset.mem_univ w)
  rw [dw,zero_add] at single
  have cost := mul_le_mul_of_nonneg_right unit (M.marked_nonneg w)
  rw [one_mul] at cost
  have eq := M.internal_weights hx
  have wb := M.weighted_nonneg x
  have gap := M.loss_nonneg hx
  have p := M.pure_bound hx
  have bound := M.mark_size hx
  omega

theorem F_D_sum {x : V} (hx : x∈M.D) (b : V→ℤ) :
    (∑ w∈M.D,M.F x w*b w)=∑ w,M.F x w*b w :=
  supported_sum M.D _ (fun w hw => by rw [M.F_out hx (Finset.mem_compl.mpr hw),zero_mul])

theorem F_pure_sight {x y j : V} (hx : x∈M.D) (hy : y∈M.D) (pj : j∈M.pure y) :
    M.sight (M.F x) j=M.F x y := by
  have a := (M.pure_char pj).2.2
  change (∑w,M.F x w*M.A w j)=_
  rw [←M.F_D_sum hx]
  calc _ = ∑ w∈M.D,M.F x w*hit y w := Finset.sum_congr rfl (fun w hw => by
              rw [show M.A w j=M.A j w from a_symm M.G _ _,a w hw])
       _ = _ := by simp [hit,mul_ite,hy]

theorem Fsym {x y : V} (hx : x∈M.D) (hy : y∈M.D) : M.F x y=M.F y x := by
  obtain ⟨i,pi⟩ := M.has_pure hx
  obtain ⟨j,pj⟩ := M.has_pure hy
  have oj := (M.pure_char pj).2.1
  have eq := M.F_comm hx pi j
  have zero : (∑h∈M.O,M.A i h*M.S h j)=0 := Finset.sum_eq_zero (fun h oh => by
    rw [show M.S h j=M.S j h from s_symm M.G h j,←M.F_at hy pj,M.F_out hy oh,mul_zero])
  rw [M.F_pure_sight hx hy pj,M.ordinary.mp oj,mul_zero,add_zero,zero,add_zero,
    M.T_ordinary_right oj,show M.S x j=M.S j x from s_symm M.G x j,←M.F_at hy pj] at eq
  exact eq.symm

end
end Conway690.Model

/- A vertex with positive ordinary residual needs at least three marked neighbors. With at most five marks the common-neighbor cap rules this out. Thus every exterior slack entry has its expected value. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem supported_mass {x : V} (hx : x∈M.D) : (∑ w∈M.D,M.F x w)=M.δ x :=
  (supported_sum M.D _ (fun _ nw => M.F_out hx (Finset.mem_compl.mpr nw))).trans (M.Fmass hx)

theorem column_mass {w : V} (hw : w∈M.D) : (∑ x∈M.D,M.F x w)=M.δ w := by
  rw [Finset.sum_congr rfl (fun x hx => M.Fsym hx hw),M.supported_mass hw]

theorem weights_pure_bound {x : V} (hx : x∈M.D) :
    16-2*(M.D.card : ℤ)+M.profileLoss x ≤ (M.pure x).card := by
  have cost : (∑ w∈M.D,M.F x w)≤∑ w∈M.D,M.F x w*(M.δ w+M.markedDegree w) := by
    apply Finset.sum_le_sum
    intro w hw
    have pos := M.mark.mp hw
    have d := M.marked_nonneg w
    have le := mul_le_mul_of_nonneg_left (show 1≤M.δ w+M.markedDegree w by omega) (M.Fpos x w)
    simpa only [mul_one] using le
  rw [M.F_D_sum hx,M.supported_mass hx] at cost
  have inside := M.internal_weights hx
  have w := M.weighted_nonneg x
  have pure := M.pure_bound hx
  omega

theorem profiles_residual {z : V} (oz : z∈M.O) : M.residual z=∑ x∈M.D,M.profileGap x z := by
  have comm : (∑ x∈M.D,M.sight (M.F x) z)=M.weightedDegree z := by
    have localize (x : V) (hx : x∈M.D) : M.sight (M.F x) z=∑ w∈M.D,M.F x w*M.A w z :=
      (M.F_D_sum hx (fun w => M.A w z)).symm
    rw [Finset.sum_congr rfl localize,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    rw [←Finset.sum_mul,M.column_mass hw,show M.A w z=M.A z w from a_symm M.G w z,mul_comm]
  have split := M.split_O_D (fun h => M.S h z)
  have col : (∑h,M.S h z)=∑h,M.S z h := Finset.sum_congr rfl (fun h _ => s_symm M.G h z)
  rw [col,M.row_budget,M.ordinary.mp oz,mul_zero,zero_add] at split
  change M.residual z+(∑h∈M.D,M.S h z)=M.weightedDegree z at split
  change M.residual z=∑x∈M.D,(M.sight (M.F x) z-M.S x z)
  rw [Finset.sum_sub_distrib,comm]
  omega

theorem profile_cover {x z : V} (hx : x∈M.D) (oz : z∈M.O) :
    ((M.pure x).card : ℤ)*M.profileGap x z≤2*M.residual z := by
  have degreeBound (h : V) (oh : h∈M.O) : ∑ i∈M.pure x,M.A i h ≤ 2 := by
    have goal (i : V) (pi : i∈M.pure x) : M.A i h=M.A x i*M.A h i := by
      have adj := (M.pure_char pi).1
      rw [show M.A x i=1 by simp [A,Conway690Base.a,adj],one_mul]; exact a_symm M.G i h
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => M.A x i*M.A h i)
      (Finset.subset_univ (M.pure x)) (fun i _ _ => mul_nonneg (M.anonneg x i) (M.anonneg h i))
    have lim := M.cap2 (show x≠h from fun e => (Finset.mem_compl.mp oh) (e ▸ hx))
    rw [Finset.sum_congr rfl goal]
    exact sub.trans ((c_eq M.G x h).ge.trans lim)
  calc _ = ∑ _i∈M.pure x,M.profileGap x z := by simp [mul_sub]
       _ = ∑ i∈M.pure x,∑ h∈M.O,M.A i h*M.S h z :=
         Finset.sum_congr rfl (fun _ pi => M.profile_gap_comm hx pi oz)
       _ = ∑ h∈M.O,(∑ i∈M.pure x,M.A i h)*M.S h z := by
         rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
       _ ≤ ∑ h∈M.O,2*M.S h z := Finset.sum_le_sum (fun h hh =>
         mul_le_mul_of_nonneg_right (degreeBound h hh) (M.sne h z))
       _ = _ := (Finset.mul_sum _ _ _).symm

theorem modest_bad {z : V} (bz : z∈M.bad) :
    9-(M.D.card : ℤ)≤M.residual z ∧ 3≤(M.markedNeighbors z).card := by
  obtain ⟨oz,rpos⟩ := Finset.mem_filter.mp bz
  obtain ⟨x,hx,pos⟩ : ∃ x∈M.D,0<M.profileGap x z := by
    by_contra! none
    have sum := Finset.sum_nonpos none
    rw [← M.profiles_residual oz] at sum
    omega
  have need := M.weights_pure_bound hx
  have cov := M.profile_cover hx oz
  have loss := Finset.single_le_sum (s := M.O) (f := M.profileGap x) (fun t ot => M.pg_nonneg hx ot) oz
  change M.profileGap x z≤M.profileLoss x at loss
  have lower := mul_le_mul_of_nonneg_left (show 1≤M.profileGap x z by omega)
    (show 0≤((M.pure x).card : ℤ) by positivity)
  rw [mul_one] at lower
  have le := M.residual_le_row (z := z)
  change M.residual z≤∑ h,M.S z h at le
  rw [M.row_budget,M.ordinary.mp oz,mul_zero,zero_add] at le
  change M.residual z≤M.weightedDegree z at le
  have weighted := M.weighted_le z
  change M.weightedDegree z≤(∑x∈M.D,M.A z x)+6-(M.D.card : ℤ) at weighted
  rw [M.marked_count] at weighted
  omega

theorem modest_partner {h z : V} (oh : h∈M.O) (oz : z∈M.O) (pos : 0<M.S h z) :
    3≤(M.markedNeighbors h).card ∧ (M.markedNeighbors h∩M.markedNeighbors z).card≤1 ∧
    M.S h z≤2-((M.markedNeighbors h∩M.markedNeighbors z).card : ℤ) := by
  have lower := Finset.single_le_sum (s := M.O) (f := fun i => M.S i h) (fun i _ => M.sne i h) oz
  change M.S z h≤M.residual h at lower
  rw [show M.S z h=M.S h z from s_symm M.G z h] at lower
  have bh : h∈M.bad := Finset.mem_filter.mpr ⟨oh,by omega⟩
  have sizes := M.modest_bad bh
  have ne : h≠z := by rintro rfl; have q : M.S h h=0 := s_diag M.G h; omega
  have off := s_off M.G ne
  change M.S h z=2-M.C h z-M.A h z at off
  have an := M.anonneg h z
  have common := M.common_marks h z
  exact ⟨sizes.2,by omega,by omega⟩

theorem modest_good (small : M.D.card≤5) (z : V) : z∉M.bad := by
  intro bz
  obtain ⟨oz,rpos⟩ := Finset.mem_filter.mp bz
  have rz := M.modest_bad bz
  obtain ⟨j,oj,positive⟩ : ∃ j∈M.O,0<M.S j z := by
    by_contra! none
    have upper := Finset.sum_nonpos none
    change M.residual z≤0 at upper
    omega
  have zj := M.modest_partner oj oz positive
  have u := M.union_marks j z
  have cj := Finset.card_union_add_card_inter (M.markedNeighbors j) (M.markedNeighbors z)
  have five : M.D.card=5 := by omega
  have three : (M.markedNeighbors z).card=3 := by omega
  let outside := M.D \ M.markedNeighbors z
  have two : outside.card=2 := by simp [outside,Finset.card_sdiff_of_subset (M.marked_subset z),five,three]
  obtain ⟨a,b,ab,out⟩ := Finset.card_eq_two.mp two
  have points (h : V) (oh : h∈M.O) (pos : 0<M.S h z) :
      a∈M.markedNeighbors h ∧ b∈M.markedNeighbors h ∧ M.S h z≤1 := by
    have info := M.modest_partner oh oz pos
    have cover := M.union_marks h z
    have sum := Finset.card_union_add_card_inter (M.markedNeighbors h) (M.markedNeighbors z)
    have counts := Finset.card_sdiff_add_card_inter (M.markedNeighbors h) (M.markedNeighbors z)
    have sub : M.markedNeighbors h \ M.markedNeighbors z ⊆ outside :=
      fun t ht => Finset.mem_sdiff.mpr ⟨M.marked_subset h (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have within : outside ⊆ M.markedNeighbors h := eq ▸ Finset.sdiff_subset
    exact ⟨within (out ▸ by simp),within (out ▸ by simp),by omega⟩
  have bound (q : V) (which : q=a ∨ q=b) (h : V) (oh : h∈M.O) : M.S h z≤M.A q h := by
    by_cases pos : 0<M.S h z
    · obtain ⟨ha,hb,limit⟩ := points h oh pos
      have hq : q∈M.markedNeighbors h := which.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
      have adj := (Finset.mem_filter.mp hq).2.symm
      rw [show M.A q h=1 by simp [A,Conway690Base.a,adj]]
      exact limit
    · have n := M.anonneg q h; omega
  have rem := M.common_bound (fun h => M.S h z) (bound a (Or.inl rfl)) (bound b (Or.inr rfl))
  change M.residual z≤M.C a b at rem
  have lim := M.cap2 ab
  omega

theorem profile_exact {x z : V} (hx : x∈M.D) (oz : z∈M.O) : M.S x z=M.sight (M.F x) z := by
  have good : z∉M.bad := by
    by_cases six : M.D.card=6
    · exact M.six_good six z
    · have n := M.support_range; exact M.modest_good (by omega) z
  have empty : M.residual z=0 := by
    have n := M.resid_nonneg z
    by_contra ne
    exact good (Finset.mem_filter.mpr ⟨oz,by omega⟩)
  have sum := (M.profiles_residual oz).symm.trans empty
  have g := zero_on (fun t ht => M.pg_nonneg ht oz) sum hx
  change M.sight (M.F x) z-M.S x z=0 at g
  omega

end
end Conway690.Model

/- Commutation at a pure neighbor and a marked vertex determines the internal slack. A positive weight then identifies an admissible missing edge. -/

namespace Conway690.Model
open Conway690Base
open scoped Classical BigOperators
noncomputable section
variable (M : Model)

theorem internal_profile {x y : V} (hx : x∈M.D) (hy : y∈M.D) :
    T 14 M.G x y=M.F y x+(∑ w∈M.D,M.F y w*M.F x w)+
      (∑ w∈M.D,M.F y w*M.A w x)+(∑ w∈M.D,M.F x w*M.A w y) := by
  obtain ⟨i,pi⟩ := M.has_pure hx
  obtain ⟨_,oi,only⟩ := M.pure_char pi
  have eq := M.F_comm hx pi y
  have one (w : V) (hw : w∈M.D) :
      ∑ h∈M.O,M.A i h*M.A w h=2-hit x w-M.F x w-M.A w x := by
    have inner : (∑ h∈M.D,M.A i h*M.A w h)=M.A w x := by
      calc _ = ∑ h∈M.D,hit x h*M.A w h := Finset.sum_congr rfl (fun h hh => by rw [only h hh])
           _ = _ := by simp [hit,ite_mul,hx]
    have total := M.split_O_D (fun h => M.A i h*M.A w h)
    rw [inner,← c_eq] at total
    have ne : i≠w := fun e => (Finset.mem_compl.mp oi) (e.symm ▸ hw)
    have off := s_off M.G ne
    change M.S i w=2-c M.G i w-M.A i w at off
    rw [only w hw,←M.F_at hx pi] at off
    omega
  have outside : (∑ h∈M.O,M.A i h*M.S h y)=
      2*M.δ y-M.F y x-(∑ w∈M.D,M.F y w*M.F x w)-(∑ w∈M.D,M.F y w*M.A w x) := by
    calc _ = ∑h∈M.O,∑w∈M.D,M.F y w*(M.A i h*M.A w h) := by
               apply Finset.sum_congr rfl
               intro h oh
               rw [show M.S h y=M.S y h from s_symm M.G h y,M.profile_exact hy oh]
               change M.A i h*(∑ w,M.F y w*M.A w h)=_
               rw [←M.F_D_sum hy,Finset.mul_sum]
               exact Finset.sum_congr rfl (fun _ _ => by ring)
         _ = ∑w∈M.D,∑h∈M.O,M.F y w*(M.A i h*M.A w h) := Finset.sum_comm
         _ = ∑w∈M.D,M.F y w*(2-hit x w-M.F x w-M.A w x) :=
               Finset.sum_congr rfl (fun w hw => by rw [← Finset.mul_sum,one w hw])
         _ = _ := by
               have unit : (∑w∈M.D,M.F y w*hit x w)=M.F y x := by simp [hit,mul_ite,hx]
               simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,unit,M.supported_mass hy]
               ring
  have sightY : M.sight (M.F x) y=∑w∈M.D,M.F x w*M.A w y := (M.F_D_sum hx _).symm
  rw [outside,sightY] at eq
  omega

theorem profile_diagonal {x : V} (hx : x∈M.D) :
    M.F x x=0 ∧ (∑w∈M.D,M.F x w*M.A w x)=0 := by
  have eq := M.internal_profile hx hx
  have val : T 14 M.G x x=M.δ x := by simp [T,δ,s_diag]
  rw [val] at eq
  have sq : (∑w∈M.D,M.F x w)≤∑ w∈M.D,M.F x w*M.F x w := by
    apply Finset.sum_le_sum
    intro w _
    have p := M.Fpos x w
    rcases p.eq_or_lt with zero|pos
    · rw [←zero,mul_zero]
    · have le := mul_le_mul_of_nonneg_right (show 1≤M.F x w by omega) p
      simpa only [one_mul] using le
  rw [M.supported_mass hx] at sq
  have an := Finset.sum_nonneg (s := M.D) (fun w _ => mul_nonneg (M.Fpos x w) (M.anonneg w x))
  have f := M.Fpos x x
  omega

theorem missing {x y : V} (hx : x∈M.D) (hy : y∈M.D) (pos : 0<M.F x y) : x≠y ∧ ¬M.G.Adj x y := by
  obtain ⟨diag,zero⟩ := M.profile_diagonal hx
  have sep : x≠y := by rintro rfl; omega
  refine ⟨sep,?_⟩
  intro adj
  have slot := zero_on (fun w (_ : w∈M.D) => mul_nonneg (M.Fpos x w) (M.anonneg w x)) zero hy
  rw [show M.A y x=1 by simp [A,a,adj.symm],mul_one] at slot
  omega

theorem inside_dominates {x y : V} (hx : x∈M.D) (hy : y∈M.D) (ne : x≠y) :
    M.F y x+(∑w∈M.D,M.F x w*M.A w y)≤M.S x y := by
  have eq := M.internal_profile hx hy
  have val : T 14 M.G x y=M.S x y := by simp [T,ne,S]
  rw [val] at eq
  have q := Finset.sum_nonneg (s := M.D) (fun w _ => mul_nonneg (M.Fpos y w) (M.Fpos x w))
  have e := Finset.sum_nonneg (s := M.D) (fun w _ => mul_nonneg (M.Fpos y w) (M.anonneg w x))
  omega

theorem partner_slot {u v z : V} (hu : u∈M.D) (hv : v∈M.D) (pos : 0<M.F v u) (ne : v≠z)
    (adj : M.G.Adj u z) : 1≤M.S v z := by
  have le := Finset.single_le_sum (s := M.D) (f := fun w => M.F v w*M.A w z)
    (fun w _ => mul_nonneg (M.Fpos v w) (M.anonneg w z)) hu
  rw [show M.A u z=1 by simp [A,a,adj],mul_one] at le
  by_cases hz : z∈M.D
  · have b := M.inside_dominates hv hz ne
    have n := M.Fpos z v
    omega
  · have eq := M.profile_exact hv (Finset.mem_compl.mpr hz)
    change M.S v z=∑w,M.F v w*M.A w z at eq
    rw [←M.F_D_sum hv] at eq
    omega

theorem completion (M : Model) : ∃ u v, M.Room u v := by
  have bounds := M.support_range
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<M.D.card by omega)
  have mass := M.supported_mass hu
  have positive := M.mark.mp hu
  obtain ⟨v,hv,pos⟩ : ∃ v∈M.D,0<M.F u v := by
    by_contra! none
    have le := Finset.sum_nonpos none
    omega
  have reverse : 0<M.F v u := (M.Fsym hu hv) ▸ pos
  obtain ⟨ne,na⟩ := M.missing hu hv pos
  refine ⟨u,v,ne,na,?_,?_,?_⟩
  · have bound := M.inside_dominates hu hv ne
    have n := Finset.sum_nonneg (s := M.D) (fun w _ => mul_nonneg (M.Fpos u w) (M.anonneg w v))
    have off := s_off M.G ne
    change M.S u v=2-M.C u v-M.A u v at off
    have a0 := M.anonneg u v
    omega
  · intro z adj
    exact M.partner_slot hu hv reverse (fun e => na (e.symm ▸ adj)) adj
  · intro z adj
    exact M.partner_slot hv hu pos (fun e => na (e.symm ▸ adj).symm) adj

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
end Conway690.Model

/- Degree bounds and equality at the extremal edge count from the merged Conway reduction
by Cryptokraken974, under the Apache License 2.0. -/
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

/- The edge-insertion criterion and degree sum from the merged Conway reduction by galkatz373, under the Apache License 2.0. -/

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

theorem edgeSet_add_edge {V : Type*} [Fintype V] [DecidableEq V]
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

abbrev Bound (G : SimpleGraph (Fin 99)) : Prop := ∀ x y, x≠y →
    (G.neighborSet x ∩ G.neighborSet y).ncard≤2 ∧
    (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard≤1)

abbrev ConwayRegular (G : SimpleGraph (Fin 99)) : Prop := G.IsSRGWith 99 14 1 2

/-- At the extremal edge count the degree and both codegree bounds are attained. -/
theorem regular693 (G : SimpleGraph (Fin 99)) (edges : G.edgeSet.ncard=693) (cap : Bound G) :
    ConwayRegular G := by
  let a := Conway690Base.a G
  have degrees := denseMaxDegree G (by omega) cap
  have sum := deficiency_sum G degrees
  rw [edges] at sum
  have normal (x : Fin 99) : G.degree x=14 := by
    have le := Finset.single_le_sum (s := Finset.univ) (f := fun x => 14-G.degree x)
      (fun t _ => Nat.zero_le _) (Finset.mem_univ x)
    have upper := degrees x
    omega
  have asq (x y : Fin 99) : a x y*a x y=a x y := by
    change Conway690Base.a G x y * Conway690Base.a G x y = Conway690Base.a G x y
    rcases Conway690Base.a_cases G x y with e|e <;> rw [e] <;> decide
  have total : ∑ x,∑ y,a x y=1386 := by
    change ∑ x,∑ y,Conway690Base.a G x y=1386
    simp_rw [Conway690Base.a_sum,normal]
    norm_num
  have base (x y : Fin 99) (ne : x≠y) : (∑ z,a x z*a y z)+a x y≤2 := by
    obtain ⟨lim,edge⟩ := cap x y ne
    change (∑ z,Conway690Base.a G x z*Conway690Base.a G y z)+Conway690Base.a G x y≤2
    rw [← Conway690Base.c_eq]
    unfold Conway690Base.c Conway690Base.a
    by_cases adj : G.Adj x y
    · rw [if_pos adj]; have := edge adj; omega
    · rw [if_neg adj]; omega
  have both := c50_counts a (Conway690Base.a_symm G) (Conway690Base.a_diag G) asq total base
  have exactCount (x y : Fin 99) (ne : x≠y) :
      (((G.commonNeighbors x y).ncard : ℕ):ℤ) + (if G.Adj x y then 1 else 0) = 2 := by
    have eq := both x y ne
    change (∑ z,Conway690Base.a G x z*Conway690Base.a G y z)+Conway690Base.a G x y=2 at eq
    rw [← Conway690Base.c_eq] at eq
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

end ConwayResearch

/- The three missing edges can be recovered successively. -/
namespace ConwayResearch
open scoped Classical BigOperators
open Conway690Base

noncomputable def nearModel (G : SimpleGraph (Fin 99)) (lo : 690≤G.edgeSet.ncard)
    (hi : G.edgeSet.ncard≤692) (bound : Bound G) : Conway690.Model := by
  have degrees := denseMaxDegree G lo bound
  have cap : packed G := by
    intro x y ne
    obtain ⟨common,localCap⟩ := bound x y ne
    unfold c a
    by_cases adj : G.Adj x y
    · rw [if_pos adj]; have := localCap adj; omega
    · rw [if_neg adj]; omega
  have nonneg (x : Fin 99) : 0≤d 14 G x := by unfold d; have := degrees x; omega
  have total : (∑ z,d 14 G z)=((1386-2*G.edgeSet.ncard : ℕ):ℤ) := by
    calc (∑ z,d 14 G z)=∑ z,((14-G.degree z : ℕ):ℤ) := by
           apply Finset.sum_congr rfl
           intro z _
           rw [Nat.cast_sub (degrees z)]; rfl
         _ = _ := by exact_mod_cast deficiency_sum G degrees
  have size : 0<(∑ z,d 14 G z) ∧ (∑ z,d 14 G z)≤6 := by rw [total]; omega
  exact ⟨G,cap,nonneg,size⟩

theorem extend_near (G : SimpleGraph (Fin 99)) (lo : 690≤G.edgeSet.ncard)
    (hi : G.edgeSet.ncard≤692) (bound : Bound G) :
    ∃ u v, u≠v ∧ ¬G.Adj u v ∧ (G ⊔ SimpleGraph.edge u v).edgeSet.ncard=G.edgeSet.ncard+1 ∧
      Bound (G ⊔ SimpleGraph.edge u v) := by
  let M := nearModel G lo hi bound
  obtain ⟨u,v,ne,na,c,left,right⟩ := M.completion
  have cn : (G.neighborSet u ∩ G.neighborSet v).ncard≤1 := by
    change (((G.neighborSet u ∩ G.neighborSet v).ncard : ℕ):ℤ)≤1 at c
    omega
  have l (z : Fin 99) (adj : G.Adj u z) := M.room_codegree
    (show v≠z from fun e => na (e.symm ▸ adj)) (left z adj)
  have r (z : Fin 99) (adj : G.Adj v z) := M.room_codegree
    (show u≠z from fun e => na (e.symm ▸ adj).symm) (right z adj)
  exact ⟨u,v,ne,na,valid_of_add_edge bound ne na cn l r⟩

/-- Each successor step adds one previously absent edge. -/
def CompletesIn : ℕ→SimpleGraph (Fin 99)→Prop
  | 0,G => ConwayRegular G
  | n+1,G => ∃ u v,u≠v ∧ ¬G.Adj u v ∧ CompletesIn n (G ⊔ SimpleGraph.edge u v)

theorem complete_steps {n : ℕ} (small : n≤3) (G : SimpleGraph (Fin 99)) (edges : G.edgeSet.ncard+n=693)
    (bounds : Bound G) : CompletesIn n G := by
  induction n generalizing G with
  | zero => exact regular693 G (by omega) bounds
  | succ n ih =>
    obtain ⟨u,v,ne,na,next,packed⟩ := extend_near G (by omega) (by omega) bounds
    exact ⟨u,v,ne,na,ih (by omega) _ (by omega) packed⟩

theorem contains_completion {n : ℕ} {G : SimpleGraph (Fin 99)} (cert : CompletesIn n G) :
    ∃ K : SimpleGraph (Fin 99), G≤K ∧ ConwayRegular K ∧ K.edgeSet.ncard=G.edgeSet.ncard+n := by
  induction n generalizing G with
  | zero => exact ⟨G,le_rfl,cert,by omega⟩
  | succ n ih =>
    obtain ⟨u,v,ne,na,rest⟩ := cert
    obtain ⟨K,supergraph,regular,edges⟩ := ih rest
    have one := edgeSet_add_edge G ne na
    exact ⟨K,le_trans le_sup_left supergraph,regular,by omega⟩

/-- Every packing with at least 690 and at most 693 edges completes in exactly its edge deficit. -/
theorem dense_completion (G : SimpleGraph (Fin 99)) (lo : 690≤G.edgeSet.ncard)
    (hi : G.edgeSet.ncard≤693) (bounds : Bound G) : CompletesIn (693-G.edgeSet.ncard) G :=
  complete_steps (by omega) G (by omega) bounds

end ConwayResearch

/- The missing-edge set is uniquely determined by the original packing. -/
namespace ConwayResearch
open Conway690Base Conway690
open scoped Classical BigOperators
noncomputable section

theorem unchanged_row {G K : SimpleGraph V} (sub : G≤K) {i : V} (deg : G.degree i=K.degree i) (z : V) :
    a K i z=a G i z := by
  have incl : G.neighborFinset i⊆K.neighborFinset i := fun w hw =>
    (K.mem_neighborFinset i w).mpr (sub ((G.mem_neighborFinset i w).mp hw))
  have eq := Finset.eq_of_subset_of_card_le incl (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using deg.ge)
  have adj : K.Adj i z ↔ G.Adj i z := by
    rw [← K.mem_neighborFinset,← G.mem_neighborFinset,eq]
  simp only [a,adj]

theorem ordinary_row (M : Model) {K : SimpleGraph V} (sub : M.G≤K) (regular : ConwayRegular K)
    {i : V} (oi : i∈M.O) (z : V) : a K i z=M.A i z := by
  have kd := regular.regular i
  have gi := M.ordinary.mp oi
  change 14-(M.G.degree i : ℤ)=0 at gi
  exact unchanged_row sub (by omega) z

theorem srg_counts {K : SimpleGraph V} (regular : ConwayRegular K) {i y : V} (ne : i≠y) :
    c K i y+a K i y=2 := by
  by_cases adj : K.Adj i y
  · have count := regular.of_adj i y adj
    rw [Set.fintypeCard_eq_ncard] at count
    change (K.neighborSet i ∩ K.neighborSet y).ncard=1 at count
    simp [c,a,adj,count]
  · have count := regular.of_not_adj ne adj
    rw [Set.fintypeCard_eq_ncard] at count
    change (K.neighborSet i ∩ K.neighborSet y).ncard=2 at count
    simp [c,a,adj,count]

/-- A pure ordinary neighbor witnesses the change in adjacency between each pair of marks. -/
theorem determined (M : Model) {K : SimpleGraph V} (sub : M.G≤K) (regular : ConwayRegular K) {x y : V}
    (hx : x∈M.D) (hy : y∈M.D) : a K x y-M.A x y=M.F x y := by
  obtain ⟨i,pi⟩ := M.has_pure hx
  obtain ⟨_,oi,only⟩ := M.pure_char pi
  have ne : i≠y := fun e => (Finset.mem_compl.mp oi) (e.symm ▸ hy)
  have off := s_off M.G ne
  change M.S i y=2-M.C i y-M.A i y at off
  have exactK := srg_counts regular ne
  rw [ordinary_row M sub regular oi y] at exactK
  have diff : c K i y-M.C i y=a K y x-M.A y x := by
    have split (w : V) : a K i w*a K y w-M.A i w*M.A y w=M.A i w*(a K y w-M.A y w) := by
      rw [ordinary_row M sub regular oi]; ring
    have outside (w : V) (nw : w∉M.D) : M.A i w*(a K y w-M.A y w)=0 := by
      rw [a_symm K y w,show M.A y w=M.A w y from a_symm M.G y w,
        ordinary_row M sub regular (Finset.mem_compl.mpr nw),sub_self,mul_zero]
    change c K i y-c M.G i y=_
    rw [c_eq,c_eq,←Finset.sum_sub_distrib,Finset.sum_congr rfl (fun w _ => split w),←supported_sum M.D _ outside]
    calc _ = ∑w∈M.D,hit x w*(a K y w-M.A y w) := Finset.sum_congr rfl (fun w hw => by rw [only w hw])
         _ = _ := by simp [hit,ite_mul,hx]
  rw [a_symm K y x,show M.A y x=M.A x y from a_symm M.G y x] at diff
  rw [M.F_at hx pi]
  omega

theorem graph_eq_of_indicators {J K : SimpleGraph V} (eq : ∀ x y,a J x y=a K x y) : J=K := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  have iffAdj (L : SimpleGraph V) : a L x y=1 ↔ L.Adj x y := by
    by_cases adj : L.Adj x y <;> simp [a,adj]
  rw [←iffAdj J,←iffAdj K,eq]

theorem only_supergraph (M : Model) {J K : SimpleGraph V}
    (subJ : M.G≤J) (regJ : ConwayRegular J) (subK : M.G≤K) (regK : ConwayRegular K) : J=K := by
  apply graph_eq_of_indicators
  intro x y
  by_cases hx : x∈M.D
  · by_cases hy : y∈M.D
    · have j := determined M subJ regJ hx hy
      have k := determined M subK regK hx hy
      omega
    · have oy := Finset.mem_compl.mpr hy
      rw [a_symm J x y,a_symm K x y,ordinary_row M subJ regJ oy,ordinary_row M subK regK oy]
  · have ox := Finset.mem_compl.mpr hx
    rw [ordinary_row M subJ regJ ox,ordinary_row M subK regK ox]

theorem edge_bound (G : SimpleGraph V) (lo : 690≤G.edgeSet.ncard) (pack : Bound G) : G.edgeSet.ncard≤693 := by
  have deg := denseMaxDegree G lo pack
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => deg x)
  rw [G.sum_degrees_eq_twice_card_edges,←Set.ncard_coe_finset,G.coe_edgeFinset] at sum
  norm_num [V] at sum
  omega

/-- Every packing on 99 vertices with at least 690 edges has exactly one strongly regular
supergraph of the indicated parameters on the same labeled vertices. -/
theorem unique_completion (G : SimpleGraph V) (lo : 690≤G.edgeSet.ncard) (pack : Bound G) :
    ∃! K : SimpleGraph V,G≤K ∧ ConwayRegular K := by
  have hi := edge_bound G lo pack
  obtain ⟨K,sub,reg,_⟩ := contains_completion (dense_completion G lo hi pack)
  refine ⟨K,⟨sub,reg⟩,?_⟩
  rintro J ⟨subJ,regJ⟩
  by_cases near : G.edgeSet.ncard≤692
  · let M := nearModel G lo near pack
    exact only_supergraph M subJ regJ sub reg
  · have regG := regular693 G (by omega) pack
    apply graph_eq_of_indicators
    intro x y
    have j : G.degree x=J.degree x := (regG.regular x).trans (regJ.regular x).symm
    have k : G.degree x=K.degree x := (regG.regular x).trans (reg.regular x).symm
    rw [unchanged_row subJ j,unchanged_row sub k]

end
end ConwayResearch

/- Existence at each of the four edge counts is equivalent to the original strongly
regular graph existence problem. -/

namespace ConwayResearch
open Conway690Base Conway690
open scoped Classical BigOperators

theorem bound_of_regular {K : SimpleGraph V} (reg : ConwayRegular K) : Bound K := by
  intro x y ne
  have e := srg_counts reg ne
  unfold c a at e
  by_cases adj : K.Adj x y
  · rw [if_pos adj] at e
    exact ⟨by omega,fun _ => by omega⟩
  · rw [if_neg adj] at e
    exact ⟨by omega,fun h => False.elim (adj h)⟩

theorem bound_subgraph {G K : SimpleGraph V} (sub : G≤K) (pack : Bound K) : Bound G := by
  intro x y ne
  have inc : G.neighborSet x ∩ G.neighborSet y ⊆ K.neighborSet x ∩ K.neighborSet y :=
    fun _ hm => ⟨sub hm.1,sub hm.2⟩
  have smaller := Set.ncard_le_ncard inc
  obtain ⟨upper,upperAdj⟩ := pack x y ne
  exact ⟨smaller.trans upper,fun adj => smaller.trans (upperAdj (sub adj))⟩

theorem subgraph_with_edges (K : SimpleGraph V) (reg : ConwayRegular K) {m : ℕ} (hm : m≤693) :
    ∃ G : SimpleGraph V,G≤K ∧ G.edgeSet.ncard=m ∧ Bound G := by
  have handshake := K.sum_degrees_eq_twice_card_edges
  have degree (x : V) : K.degree x=14 := reg.regular x
  simp_rw [degree] at handshake
  norm_num [V] at handshake
  have enough : m≤K.edgeFinset.card := by omega
  obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq enough
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (t : Set (Sym2 V))
  have incl : (t : Set (Sym2 V))⊆K.edgeSet := fun e he => by
    have h := sub he; simpa only [SimpleGraph.mem_edgeFinset] using h
  have eq : G.edgeSet=(t : Set (Sym2 V)) := by
    change (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).edgeSet=_
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    exact ⟨fun h => h.1,fun he => ⟨he,K.not_isDiag_of_mem_edgeSet (incl he)⟩⟩
  have graphSub : G≤K := by
    intro x y adj
    change s(x,y)∈K.edgeSet
    apply incl
    rw [←eq]
    exact adj
  refine ⟨G,graphSub,?_,bound_subgraph graphSub (bound_of_regular reg)⟩
  rwa [eq,Set.ncard_coe_finset]

theorem packing_exists_iff {m : ℕ} (lo : 690 ≤ m) (hi : m≤693) :
    (∃ G : SimpleGraph V,G.edgeSet.ncard=m ∧ Bound G) ↔ ∃ K : SimpleGraph V,ConwayRegular K := by
  constructor
  · rintro ⟨G,edges,pack⟩
    obtain ⟨K,_,reg,_⟩ := contains_completion (dense_completion G (by omega) (by omega) pack)
    exact ⟨K,reg⟩
  · rintro ⟨K,reg⟩
    obtain ⟨G,_,edges,pack⟩ := subgraph_with_edges K reg hi
    exact ⟨G,edges,pack⟩

end ConwayResearch

#print axioms ConwayResearch.regular693
#print axioms ConwayResearch.extend_near
#print axioms ConwayResearch.dense_completion
#print axioms ConwayResearch.contains_completion
#print axioms ConwayResearch.determined
#print axioms ConwayResearch.unique_completion
#print axioms ConwayResearch.subgraph_with_edges
#print axioms ConwayResearch.packing_exists_iff
