import Mathlib

/-! # The sharp edge overlap of labeled Conway 99-graphs

Distinct strongly regular graphs with parameters (99,14,1,2) on the same
labeled vertices share at most 669 edges. Swapping any two labels in such
a graph attains 669. Thus any set of 670 edges has at most one completion.
-/

open scoped Classical BigOperators
noncomputable section
namespace ConwayTrade

/-! ## Adjacency, degree, codegree and incidence counts -/

abbrev V := Fin 99
abbrev Graph := SimpleGraph V
abbrev Regular (G : Graph) := G.IsSRGWith 99 14 1 2
def a (G : Graph) (x y : V) : ℤ := if G.Adj x y then 1 else 0
def c (G : Graph) (x y : V) : ℤ := (G.neighborSet x ∩ G.neighborSet y).ncard
def hit (G : Graph) (S : Finset V) (i : V) : ℤ := ∑ x ∈ S, a G x i
def red (G H : Graph) (x : V) : Finset V := G.neighborFinset x \ H.neighborFinset x
def support (G H : Graph) : Finset V := Finset.univ.filter (fun x => G.neighborFinset x ≠ H.neighborFinset x)

theorem a_symm (G : Graph) (x y : V) : a G x y = a G y x := by simp only [a,G.adj_comm x y]
theorem a_cases (G : Graph) (x y : V) : a G x y = 0 ∨ a G x y = 1 := by
  by_cases h : G.Adj x y <;> simp [a,h]
theorem a_sum (G : Graph) (x : V) : ∑ y, a G x y = (G.degree x : ℤ) := by
  simp only [a,Finset.sum_boole]
  congr 2
  ext y
  simp

theorem c_eq (G : Graph) (x y : V) : c G x y = ∑ z, a G x z * a G y z := by
  have term (z : V) : a G x z * a G y z = (if G.Adj x z ∧ G.Adj y z then 1 else 0 : ℤ) := by
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [a,hx,hy]
  simp_rw [term]
  rw [Finset.sum_boole]
  have hs : (↑(Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)) : Set V) =
      G.neighborSet x ∩ G.neighborSet y := by ext z; simp
  rw [c,← hs,Set.ncard_coe_finset]

theorem c_diag (G : Graph) (x : V) : c G x x = (G.degree x : ℤ) := by
  rw [c_eq,← a_sum]
  exact Finset.sum_congr rfl fun y _ => by rcases a_cases G x y with h | h <;> simp [h]

theorem c_off {G : Graph} (h : Regular G) {x y : V} (ne : x ≠ y) :
    c G x y + a G x y = 2 := by
  by_cases adj : G.Adj x y
  · have v := h.of_adj x y adj
    rw [Set.fintypeCard_eq_ncard] at v
    change (G.neighborSet x ∩ G.neighborSet y).ncard=1 at v
    simp [c,a,adj,v]
  · have v := h.of_not_adj ne adj
    rw [Set.fintypeCard_eq_ncard] at v
    change (G.neighborSet x ∩ G.neighborSet y).ncard=2 at v
    simp [c,a,adj,v]

theorem c_le {G : Graph} (h : Regular G) {x y : V} (ne : x ≠ y) : c G x y ≤ 2 := by
  have := c_off h ne
  rcases a_cases G x y with ha|ha <;> omega

theorem hit_card (G : Graph) (S : Finset V) (i : V) :
    hit G S i = ((G.neighborFinset i ∩ S).card : ℤ) := by
  simp only [hit, a, Finset.sum_boole]
  congr 2
  ext x
  simp [and_comm,G.adj_comm]

theorem deg {G : Graph} (h : Regular G) (i : V) : G.degree i = 14 := h.regular i

theorem hit_total {G : Graph} (h : Regular G) (S : Finset V) :
    ∑ i, hit G S i = 14 * (S.card : ℤ) := by
  simp only [hit]
  rw [Finset.sum_comm]
  simp_rw [a_sum, deg h]
  simp [mul_comm]

theorem hit_pair (G : Graph) (S T : Finset V) :
    ∑ i, hit G S i * hit G T i = ∑ x ∈ S, ∑ y ∈ T, c G x y := by
  have term (i : V) : hit G S i * hit G T i = ∑ x ∈ S, ∑ y ∈ T, a G x i * a G y i := by
    unfold hit
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [c_eq]

theorem hit_square {G : Graph} (h : Regular G) (S : Finset V) :
    ∑ i, hit G S i ^ 2 ≤ 2 * (S.card : ℤ)^2 + 12 * S.card := by
  simp only [pow_two]
  rw [hit_pair]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, ((if y=x then 12 else 0 : ℤ) + 2) := by
      gcongr with x hx y hy
      by_cases he : y=x
      · subst y; simp [c_diag,deg h]
      · simpa [he] using c_le h (Ne.symm he)
    _ = ∑ _x ∈ S, (12 + 2 * (S.card : ℤ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.sum_add_distrib, hx, mul_comm]
    _ = _ := by simp; ring

theorem hit_cross {G : Graph} (h : Regular G) {S T : Finset V} (dis : Disjoint S T) :
    ∑ i, hit G S i * hit G T i ≤ 2 * (S.card : ℤ) * T.card := by
  rw [hit_pair]
  calc
    _ ≤ ∑ x ∈ S, ∑ _y ∈ T, (2 : ℤ) := by
      gcongr with x hx y hy
      exact c_le h (fun e => (Finset.disjoint_left.mp dis hx) (e ▸ hy))
    _ = _ := by simp; ring

theorem red_card_symm {G H : Graph} (g : Regular G) (h : Regular H) (x : V) :
    (red G H x).card = (red H G x).card := by
  simp only [red, Finset.card_sdiff, SimpleGraph.card_neighborFinset_eq_degree, deg g, deg h]
  rw [Finset.inter_comm]

theorem mem_support {G H : Graph} {x : V} :
    x ∈ support G H ↔ G.neighborFinset x ≠ H.neighborFinset x := by simp [support]

theorem red_degree (G H : Graph) (x : V) : (red G H x).card = (G \ H).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sdiff]
  rfl

def size (G : Graph) : ℕ := G.edgeSet.ncard

theorem graph_total (G : Graph) : ∑ x, G.degree x = 2 * size G := by
  simpa only [size, ← G.coe_edgeFinset, Set.ncard_coe_finset] using G.sum_degrees_eq_twice_card_edges

theorem set_total (G : Graph) : ∑ x, (G.neighborSet x).ncard = 2 * size G := by
  calc
    _ = ∑ x, G.degree x := Finset.sum_congr rfl fun x _ => by
      rw [← G.card_neighborSet_eq_degree x, Set.fintypeCard_eq_ncard]
    _ = _ := graph_total G

theorem red_set (G H : Graph) (x : V) : (red G H x).card = ((G \ H).neighborSet x).ncard := by
  have hs : (↑(red G H x) : Set V) = (G \ H).neighborSet x := by
    ext y
    simp [red]
  rw [← hs,Set.ncard_coe_finset]

theorem degree_sum (G H : Graph) :
    ∑ x, (red G H x).card = 2 * size (G \ H) := by
  calc
    _ = ∑ x, ((G \ H).neighborSet x).ncard := Finset.sum_congr rfl fun x _ => red_set G H x
    _ = _ := set_total (G \ H)

/-! ## Changed vertices and equality outside the support -/

theorem support_pos {G H : Graph} (g : Regular G) (h : Regular H) (x : V) :
    x ∈ support G H ↔ 0 < (red G H x).card := by
  rw [mem_support]
  constructor
  · intro neq
    by_contra! hz
    have sub : G.neighborFinset x ⊆ H.neighborFinset x :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz))
    exact neq (Finset.eq_of_subset_of_card_le sub (by simp [SimpleGraph.card_neighborFinset_eq_degree,deg g,deg h]))
  · intro pos eq
    simp [red,eq] at pos

theorem sum_on_support (G H : Graph) :
    ∑ x ∈ support G H, (red G H x).card = 2 * size (G \ H) := by
  rw [← degree_sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have eq : G.neighborFinset x = H.neighborFinset x := Classical.not_not.mp (fun h => hx (mem_support.mpr h))
  simp [red,eq]

theorem edge_changed {G H : Graph} {x y : V} (hxy : x ∈ red G H y) :
    x ∈ support G H ∧ y ∈ support G H := by
  obtain ⟨hg,hh⟩ := Finset.mem_sdiff.mp hxy
  have hmem {i j : V} (h1 : G.Adj i j) (h2 : ¬H.Adj i j) : i ∈ support G H :=
    mem_support.mpr fun e => h2 ((H.mem_neighborFinset i j).mp (e ▸ (G.mem_neighborFinset i j).mpr h1))
  have gAdj := (G.mem_neighborFinset y x).mp hg
  have hAdj : ¬H.Adj y x := fun a => hh ((H.mem_neighborFinset y x).mpr a)
  exact ⟨hmem gAdj.symm (fun a => hAdj a.symm),hmem gAdj hAdj⟩

theorem c_card (G : Graph) (i y : V) :
    c G i y = ((G.neighborFinset i ∩ G.neighborFinset y).card : ℤ) := by
  have hs : (↑(G.neighborFinset i ∩ G.neighborFinset y) : Set V) =
      G.neighborSet i ∩ G.neighborSet y := by ext z; simp
  rw [c,← hs,Set.ncard_coe_finset]

theorem card_difference_parts {P X Y : Finset V} (he : (P ∩ X).card = (P ∩ Y).card) :
    (P ∩ (X \ Y)).card = (P ∩ (Y \ X)).card := by
  have diff (S T : Finset V) : P ∩ (S \ T) = (P ∩ S) \ (P ∩ T) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  rw [diff, diff, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm (P∩X) (P∩Y), he]

theorem outside_balance {G H : Graph} (g : Regular G) (h : Regular H) {i : V}
    (outside : i ∉ support G H) (y : V) : hit G (red G H y) i = hit G (red H G y) i := by
  have same : G.neighborFinset i = H.neighborFinset i := Classical.not_not.mp (fun ne => outside (mem_support.mpr ne))
  have adj : G.Adj i y ↔ H.Adj i y := by
    rw [← G.mem_neighborFinset,← H.mem_neighborFinset,same]
  have ac : a G i y = a H i y := by simp [a,adj]
  have cod : c G i y = c H i y := by
    by_cases e : i=y
    · subst y; rw [c_diag,c_diag,deg g,deg h]
    · have := c_off g e
      have := c_off h e
      omega
  rw [c_card,c_card,← same] at cod
  rw [hit_card,hit_card]
  exact_mod_cast card_difference_parts (by exact_mod_cast cod)

theorem support_quadratic {G H : Graph} (g : Regular G) (h : Regular H) (y : V) :
    30 * ((red G H y).card : ℤ) - 6 * ((red G H y).card : ℤ)^2 ≤ (support G H).card := by
  let X := red G H y
  let Y := red H G y
  let D := support G H
  have dis : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have eq : (Y.card : ℤ) = X.card := by exact_mod_cast (red_card_symm g h y).symm
  have tx := hit_total g X
  have ty := hit_total g Y
  have aX := hit_square g X
  have aY := hit_square g Y
  have cross := hit_cross g dis
  rw [eq] at ty aY cross
  have pt (i : V) :
      3 * (hit G X i + hit G Y i) - (hit G X i ^ 2 + hit G Y i ^ 2) -
        4 * (hit G X i * hit G Y i) ≤ 2 * (if i ∈ D then 1 else 0 : ℤ) := by
    let b := hit G X i
    let c := hit G Y i
    have hb : 0 ≤ b := by dsimp [b]; rw [hit_card]; positivity
    have hc : 0 ≤ c := by dsimp [c]; rw [hit_card]; positivity
    change 3*(b+c)-(b^2+c^2)-4*(b*c) ≤ _
    by_cases hi : i∈D
    · rw [if_pos hi]
      have gap : 0 ≤ (b+c-1)*(b+c-2) := by
        rcases le_or_gt (b+c) 1 with le|gt
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith [mul_nonneg hb hc]
    · rw [if_neg hi]
      have same : b=c := outside_balance g h hi y
      have gap : 0 ≤ b*(b-1) := by
        rcases eq_or_lt_of_le hb with hz|hp
        · rw [←hz]; simp
        · exact mul_nonneg hb (by omega)
      nlinarith
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pt i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at sums
  change 30 * (X.card : ℤ) - 6*(X.card : ℤ)^2 ≤ (D.card : ℤ)
  nlinarith

/-! ## Distances between adjacency rows -/

theorem row_distance {G : Graph} (g : Regular G) {x z : V} (ne : x ≠ z) :
    ∑ i, (a G x i - a G z i)^2 = 24 + 2*a G x z := by
  have pt (i : V) : (a G x i-a G z i)^2 = a G x i + a G z i - 2*(a G x i*a G z i) := by
    rcases a_cases G x i with hx|hx <;> rcases a_cases G z i with hz|hz <;> simp [hx,hz]
  simp only [pt,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← c_eq,a_sum,deg g]
  have := c_off g ne
  omega

theorem row_support_at_least_26 {G : Graph} (g : Regular G) {x z : V} (ne : x ≠ z)
    {D : Finset V} (hx : x ∈ D) (hz : z ∈ D) (outside : ∀ i ∉ D, a G x i = a G z i) :
    26 ≤ D.card := by
  let p := a G x z
  have pp := a_cases G x z
  have pt (i : V) :
      (a G x i-a G z i)^2 + (if i=x then 1-p else 0) + (if i=z then 1-p else 0) ≤
        (if i∈D then 1 else 0 : ℤ) := by
    by_cases hix : i=x
    · subst i
      have diag : a G x x=0 := by simp [a]
      rw [diag,a_symm G z x]
      rcases pp with e|e <;> simp [p,e,hx,ne]
    by_cases hiz : i=z
    · subst i
      have diag : a G z z=0 := by simp [a]
      rw [diag]
      rcases pp with e|e <;> simp [p,e,hz,hix]
    simp only [if_neg hix, if_neg hiz,add_zero]
    by_cases hD : i∈D
    · rw [if_pos hD]
      rcases a_cases G x i with e|e <;> rcases a_cases G z i with f|f <;> norm_num [e,f]
    · rw [if_neg hD,outside i hD]
      norm_num
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => pt i
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter,row_distance g ne] at hs
  dsimp [p] at hs
  omega

/-! ## The number of rows concentrated on a small vertex set -/

theorem hits_nonneg (G : Graph) (S : Finset V) (i : V) : 0 ≤ hit G S i := by
  rw [hit_card]
  positivity

theorem hit_exchange (G : Graph) (S T : Finset V) :
    ∑ i ∈ T, hit G S i = ∑ x ∈ S, hit G T x := by
  unfold hit
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl fun i _ => a_symm G x i

/-- The first two moments of incidences constrain any collection of vertices
having twelve neighbors in the same small set. -/
theorem dense_rows_bound {G : Graph} (g : Regular G) (D S : Finset V)
    (dense : ∀ x ∈ S, 12 ≤ hit G D x) (j : ℤ) (hj : 0 ≤ j) :
    24*j*S.card ≤ 2*(S.card : ℤ)*(S.card-1) + j*(j+1)*D.card := by
  have inc : 12 * (S.card : ℤ) ≤ ∑ i ∈ D, hit G S i := by
    rw [hit_exchange]
    simpa [mul_comm] using Finset.sum_le_sum (s:=S) (fun x hx => dense x hx)
  let b := hit G S
  have pos (i : V) : 0 ≤ b i*(b i-1) := by
    have := hits_nonneg G S i
    change 0 ≤ b i at this
    rcases eq_or_lt_of_le this with hz|hp
    · rw [←hz]; simp
    · exact mul_nonneg this (by omega)
  have total : ∑ i, b i*(b i-1) ≤ 2*(S.card : ℤ)*(S.card-1) := by
    have pt (i : V) : b i*(b i-1) = b i^2 - b i := by ring
    simp_rw [pt]
    rw [Finset.sum_sub_distrib]
    change (∑ i, hit G S i^2) - (∑ i, hit G S i) ≤ _
    have upper := hit_square g S
    rw [hit_total g]
    nlinarith
  have part : ∑ i ∈ D, b i*(b i-1) ≤ ∑ i, b i*(b i-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => pos i)
  have pt (i : V) : (2*j)*b i ≤ b i*(b i-1) + j*(j+1) := by
    have gap : 0 ≤ (b i-j)*(b i-j-1) := by
      rcases le_or_gt (b i) j with le|gt
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  have summed := Finset.sum_le_sum (s:=D) (fun i _ => pt i)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at summed
  change 12*(S.card : ℤ) ≤ ∑ i ∈ D, b i at inc
  nlinarith [mul_le_mul_of_nonneg_left inc (show 0 ≤ 2*j by omega)]

theorem concentrated_rows {G : Graph} (g : Regular G) {D R : Finset V}
    (dense : ∀ x ∈ R, 12 ≤ hit G D x) (cost : D.card ≤ 23+R.card)
    (limit : D.card ≤ 46) : D.card ≤ 25 := by
  have probe (n : ℕ) (j : ℤ) (hj : 0 ≤ j) (room : n ≤ R.card) :
      24*j*n ≤ 2*(n : ℤ)*(n-1) + j*(j+1)*D.card := by
    obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq room
    simpa only [card] using dense_rows_bound g D S (fun x hx => dense x (sub hx)) j hj
  have r8 : R.card ≤ 8 := by
    by_contra! big
    have := probe 9 2 (by decide) (by omega)
    omega
  have r3 : R.card ≤ 3 := by
    by_contra! big
    have := probe 4 1 (by decide) (by omega)
    omega
  have r2 : R.card ≤ 2 := by
    by_contra! big
    have := probe 3 1 (by decide) (by omega)
    omega
  omega

/-! ## Vertices losing a single incident edge -/

theorem support_swap (G H : Graph) : support H G = support G H := by
  ext x
  simp [support,ne_comm]

theorem support_nonempty {G H : Graph} (ne : G ≠ H) : (support G H).Nonempty := by
  by_contra no
  apply ne
  ext x y
  have same : G.neighborFinset x = H.neighborFinset x := Classical.not_not.mp
    (fun neq => no ⟨x,mem_support.mpr neq⟩)
  rw [← G.mem_neighborFinset,← H.mem_neighborFinset,same]

theorem support_degree {G H : Graph} (g : Regular G) (h : Regular H) {y : V}
    (hy : y ∈ support G H) : 2*(red G H y).card+1 ≤ (support G H).card := by
  let X := red G H y
  let Y := red H G y
  have dis : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hz =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hz).1
  have out : y ∉ X ∪ Y := by simp [X,Y,red]
  have sub : insert y (X∪Y) ⊆ support G H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he|mem
    · exact he ▸ hy
    rcases Finset.mem_union.mp mem with hx|hx
    · exact (edge_changed hx).1
    · rw [← support_swap G H]
      exact (edge_changed hx).1
  have big := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem out,Finset.card_union_of_disjoint dis] at big
  change (red G H y).card+(red H G y).card+1 ≤ _ at big
  have := red_card_symm g h y
  omega

theorem support_le_twice {G H : Graph} (g : Regular G) (h : Regular H) :
    (support G H).card ≤ 2*size (G \ H) := by
  have hx := Finset.sum_le_sum (s:=support G H) (fun x hx => (show 1 ≤ (red G H x).card from (support_pos g h x).mp hx))
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_on_support] using hx

theorem some_leaf_before_30 {G H : Graph} (g : Regular G) (h : Regular H) (ne : G≠H)
    (small : size (G\H) ≤ 29) : ∃ y∈support G H, (red G H y).card=1 := by
  by_contra! no
  let D := support G H
  let r := fun y => (red G H y).card
  have total := sum_on_support G H
  change (∑ y∈D, r y) = _ at total
  have budget (n : ℕ) (hn : ∀ y∈D, n ≤ r y) : D.card*n ≤ 58 := by
    have sum := Finset.sum_le_sum (s:=D) hn
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,total] at sum
    omega
  have two (y) (hy : y∈D) : 2 ≤ r y := by
    have pos : 0 < r y := (support_pos g h y).mp hy
    have neq : r y ≠ 1 := no y hy
    omega
  have budget2 := budget 2 two
  have quadratic (y) : 30*(r y : ℤ)-6*(r y : ℤ)^2 ≤ D.card := support_quadratic g h y
  have four (y) (hy : y∈D) : 4 ≤ r y := by
    have lo := two y hy
    by_contra! low
    have alt : r y=2 ∨ r y=3 := by omega
    rcases alt with e|e <;> have test := quadratic y <;> rw [e] at test <;> norm_num at test <;> omega
  have budget4 := budget 4 four
  have five (y) (hy : y∈D) : 5 ≤ r y := by
    have lo := four y hy
    by_contra! low
    have eq : r y=4 := by omega
    have test := quadratic y
    rw [eq] at test
    norm_num at test
    omega
  have budget5 := budget 5 five
  have exact5 (y) (hy : y∈D) : r y=5 := by
    have many := support_degree g h hy
    change 2*r y+1 ≤ D.card at many
    have lo := five y hy
    omega
  obtain ⟨y,hy⟩ := support_nonempty ne
  have many := support_degree g h hy
  change 2*r y+1 ≤ D.card at many
  have f := exact5 y hy
  have num : D.card=11 := by omega
  have odd : ∑ i∈D, r i = 55 := calc
    _ = ∑ _i∈D,(5:ℕ) := Finset.sum_congr rfl exact5
    _ = _ := by simp [num]
  omega

theorem exists_low_up_to_24 {G H : Graph} (g : Regular G) (h : Regular H) (ne : G ≠ H)
    (small : size (G\H) ≤ 24) : ∃ y ∈ support G H, (red G H y).card = 1 :=
  some_leaf_before_30 g h ne (by omega)

theorem exists_low {G H : Graph} (g : Regular G) (h : Regular H) (ne : G ≠ H)
    (small : size (G \ H) ≤ 23) : ∃ y ∈ support G H, (red G H y).card = 1 :=
  exists_low_up_to_24 g h ne (by omega)

theorem low_partners {G H : Graph} (g : Regular G) (h : Regular H) {y : V}
    (low : (red G H y).card=1) :
    ∃ x z : V, red G H y = {x} ∧ red H G y = {z} ∧ x≠z ∧
      x∈support G H ∧ z∈support G H ∧ ∀ i ∉ support G H, a G x i=a G z i := by
  obtain ⟨x,ex⟩ := Finset.card_eq_one.mp low
  obtain ⟨z,ez⟩ := Finset.card_eq_one.mp ((red_card_symm g h y).symm.trans low)
  have mx : x∈red G H y := ex ▸ Finset.mem_singleton_self _
  have mz : z∈red H G y := ez ▸ Finset.mem_singleton_self _
  refine ⟨x,z,ex,ez,?_,(edge_changed mx).1,?_,?_⟩
  · intro he
    subst z
    exact (Finset.mem_sdiff.mp mx).2 (Finset.mem_sdiff.mp mz).1
  · rw [← support_swap G H]
    exact (edge_changed mz).1
  · intro i hi
    simpa only [ex,ez,hit,Finset.sum_singleton] using outside_balance g h hi y

theorem low_forces_support {G H : Graph} (g : Regular G) (h : Regular H) {y : V}
    (low : (red G H y).card=1) : 26 ≤ (support G H).card := by
  obtain ⟨x,z,_,_,ne,hx,hz,e⟩ := low_partners g h low
  exact row_support_at_least_26 g ne hx hz e

/-! ## The lower bound of 24 deleted edges -/

theorem partner_internal {G : Graph} (g : Regular G) {D : Finset V} {x z : V}
    (ne : x≠z) (agree : ∀ i ∉ D, a G x i = a G z i) : 12 ≤ hit G D x := by
  have sub : G.neighborFinset x \ D ⊆ G.neighborFinset x ∩ G.neighborFinset z := by
    intro i hi
    obtain ⟨hx,hD⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_inter.mpr ⟨hx,?_⟩
    have e := agree i hD
    have ax := (G.mem_neighborFinset _ _).mp hx
    by_contra hn
    have az : ¬G.Adj z i := fun h => hn ((G.mem_neighborFinset _ _).mpr h)
    simp [a,ax,az] at e
  have n := Finset.card_le_card sub
  have cap := c_le g ne
  rw [c_card] at cap
  have num := Finset.card_sdiff_add_card_inter (G.neighborFinset x) D
  rw [SimpleGraph.card_neighborFinset_eq_degree,deg g] at num
  rw [hit_card]
  omega

theorem red_hit (G H : Graph) (S : Finset V) (i : V) :
    hit (G\H) S i = (((red G H i) ∩ S).card : ℤ) := by
  rw [hit_card]
  congr 2
  ext z
  simp [red]

def denseCore (G H : Graph) : Finset V :=
  (support G H).filter (fun x => 12 ≤ hit G (support G H) x)

def leaves (G H : Graph) : Finset V := (support G H).filter fun y => (red G H y).card=1

theorem low_incidence_bound {G H : Graph} (g : Regular G) (h : Regular H) :
    (leaves G H).card ≤ ∑ x∈denseCore G H, (red G H x).card := by
  let D := support G H
  let r := fun x => (red G H x).card
  let L := leaves G H
  let R := denseCore G H
  have each (y) (hy : y∈L) : hit (G\H) R y = 1 := by
    have one := (Finset.mem_filter.mp hy).2
    obtain ⟨x,z,ex,_,ne,hx,_,agree⟩ := low_partners g h one
    have inside : x∈R := Finset.mem_filter.mpr ⟨hx,partner_internal g ne agree⟩
    rw [red_hit,ex,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr inside)]
    simp
  have lb : L.card ≤ ∑ x∈R, r x := by
    have one : ∑ y ∈ L, hit (G\H) R y = (L.card : ℤ) := by
      calc
        _ = ∑ _y∈L, (1:ℤ) := Finset.sum_congr rfl each
        _ = _ := by simp
    have cap (x) : hit (G\H) L x ≤ (r x : ℤ) := by
      rw [red_hit]
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁:=red G H x) (s₂:=L))
    rw [hit_exchange] at one
    have bound := Finset.sum_le_sum (s:=R) fun x _ => cap x
    rw [one] at bound
    exact_mod_cast bound
  exact lb

theorem support_cost_with_excess {G H : Graph} (g : Regular G) (h : Regular H) (w : V) :
    2*(support G H).card + (if w ∈ support G H \ denseCore G H ∧
      2 < (red G H w).card then 1 else 0) ≤ 2*(size (G\H)+(denseCore G H).card) := by
  let D := support G H
  let r := fun x => (red G H x).card
  let L := leaves G H
  let R := denseCore G H
  let e : ℕ := if w ∈ D\R ∧ 2 < r w then 1 else 0
  have sub : R ⊆ D := Finset.filter_subset _ _
  have lb : L.card ≤ ∑ x∈R, r x := low_incidence_bound g h
  have pt (x) (hx : x∈D\R) :
      2+(if x=w then e else 0) ≤ r x+(if x∈L then 1 else 0) := by
    have hd := (Finset.mem_sdiff.mp hx).1
    have pos : 0 < r x := (support_pos g h x).mp hd
    by_cases eq : x=w
    · subst x
      by_cases hg : 2 < r w <;> by_cases hl : w∈L <;> simp [e,hx,hg,hl]
      all_goals first | omega | exact (by
        have hn : r w ≠ 1 := fun he => hl (Finset.mem_filter.mpr ⟨hd,he⟩)
        omega)
    · simp only [if_neg eq,add_zero]
      by_cases hl : x∈L
      · simp [hl]; omega
      · have neq : r x ≠ 1 := fun he => hl (Finset.mem_filter.mpr ⟨hd,he⟩)
        simp [hl]; omega
  have point := Finset.sum_le_sum (s:=D\R) pt
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at point
  have ident : (if w∈D\R then e else 0) = e := by by_cases hw : w∈D\R <;> simp [e,hw]
  rw [ident] at point
  have num : ((D\R).filter (fun x => x∈L)).card ≤ L.card := Finset.card_le_card
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have sums := Finset.sum_sdiff (f:=r) sub
  have whole := sum_on_support G H
  change (∑ x ∈ D, r x) = _ at whole
  change 2*D.card + e ≤ 2*(size (G\H)+R.card)
  have cards := Finset.card_sdiff_add_card_eq_card sub
  omega

theorem support_cost {G H : Graph} (g : Regular G) (h : Regular H) :
    ∃ R ⊆ support G H, (∀ x∈R, 12 ≤ hit G (support G H) x) ∧
      (support G H).card ≤ size (G\H)+R.card := by
  refine ⟨denseCore G H,Finset.filter_subset _ _,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  have := support_cost_with_excess g h (0:V)
  omega

/-- Distinct labeled Conway graphs differ by at least 24 deletions. -/
theorem minimum_change {G H : Graph} (g : Regular G) (h : Regular H) (ne : G ≠ H) :
    24 ≤ size (G\H) := by
  by_contra! ns
  have small : size (G\H) ≤ 23 := by omega
  obtain ⟨y,_,one⟩ := exists_low g h ne small
  have lower := low_forces_support g h one
  obtain ⟨R,_,dense,cost⟩ := support_cost g h
  have limit := support_le_twice g h
  have upper := concentrated_rows g dense (by omega) (by omega)
  omega

/-! ## Unique completion and invariance under relabeling -/

theorem regular_size {G : Graph} (g : Regular G) : size G = 693 := by
  have tot := graph_total G
  simp [deg g] at tot
  omega

/-- Any labeled graph with at least 670 edges has at most one Conway completion. -/
theorem at_most_one_completion {B G H : Graph} (edges : 670 ≤ size B)
    (bg : B ≤ G) (bh : B ≤ H) (g : Regular G) (h : Regular H) : G = H := by
  by_contra ne
  have sep := minimum_change g h ne
  have upper : (G.edgeSet \ H.edgeSet).ncard ≤ (G.edgeSet \ B.edgeSet).ncard :=
    Set.ncard_le_ncard fun _ hx ↦ ⟨hx.1,fun hb => hx.2 (SimpleGraph.edgeSet_mono bh hb)⟩
  rw [Set.ncard_sdiff (SimpleGraph.edgeSet_mono bg)] at upper
  change 24 ≤ (G\H).edgeSet.ncard at sep
  rw [SimpleGraph.edgeSet_sdiff] at sep
  change _ ≤ size G - size B at upper
  rw [regular_size g] at upper
  omega

theorem bipartite_size (K : Graph) (S : Finset V)
    (left : ∀ i∈S, ∀ j∈S, ¬K.Adj i j)
    (right : ∀ i∉S, ∀ j∉S, ¬K.Adj i j) :
    (size K : ℤ) = ∑ i∈Finset.univ \ S, hit K S i := by
  let O := Finset.univ \ S
  have ol (i : V) : i∈O ↔ i∉S := by simp [O]
  have row (i : V) : hit K Finset.univ i = (K.degree i : ℤ) := by simp [hit_card]
  have tot : ∑ i, hit K Finset.univ i = 2 * (size K : ℤ) := by
    simp_rw [row]
    exact_mod_cast graph_total K
  have split (i : V) : hit K O i + hit K S i = hit K Finset.univ i :=
    Finset.sum_sdiff (f:=fun j => a K j i) (Finset.subset_univ S)
  have zeroL (i) (hi : i∈S) : hit K S i = 0 := Finset.sum_eq_zero
    (fun j hj => by simp [a,left j hj i hi])
  have zeroR (i) (hi : i∈O) : hit K O i = 0 := Finset.sum_eq_zero
    (fun j hj => by simp [a,right j ((ol j).mp hj) i ((ol i).mp hi)])
  have sumL : ∑ i∈S, hit K Finset.univ i = ∑ i∈S, hit K O i :=
    Finset.sum_congr rfl fun i hi => by simpa [zeroL i hi] using (split i).symm
  have sumR : ∑ i∈O, hit K Finset.univ i = ∑ i∈O, hit K S i :=
    Finset.sum_congr rfl fun i hi => by simpa [zeroR i hi] using (split i).symm
  have cols := Finset.sum_sdiff (f:=hit K Finset.univ) (Finset.subset_univ S)
  change (∑ i∈O, hit K Finset.univ i) + (∑ i∈S, hit K Finset.univ i) = _ at cols
  rw [sumL,sumR,hit_exchange K O S,tot] at cols
  change (size K : ℤ) = ∑ i∈O, hit K S i
  omega

theorem relabel_regular {G : Graph} (g : Regular G) (e : Equiv.Perm V) :
    Regular (G.comap e) := by
  let H := G.comap e
  have ae (x y : V) : a H x y = a G (e x) (e y) := by simp [a,H]
  have ce (x y : V) : c H x y = c G (e x) (e y) := by
    rw [c_eq,c_eq]
    simp_rw [ae]
    exact Equiv.sum_comp e (fun i => a G (e x) i * a G (e y) i)
  refine ⟨g.card,?_,?_,?_⟩
  · intro x
    have eq : ∑ i, a H x i = ∑ i, a G (e x) i := by
      simp_rw [ae]
      exact Equiv.sum_comp e (a G (e x))
    rw [a_sum,a_sum,deg g] at eq
    exact_mod_cast eq
  · intro x y hxy
    have adj : G.Adj (e x) (e y) := hxy
    have source := g.of_adj _ _ adj
    rw [Set.fintypeCard_eq_ncard] at source ⊢
    change (G.neighborSet (e x) ∩ G.neighborSet (e y)).ncard=1 at source
    change (H.neighborSet x ∩ H.neighborSet y).ncard=1
    have eq := ce x y
    unfold c at eq
    omega
  · intro x y ne hxy
    have nadj : ¬G.Adj (e x) (e y) := hxy
    have source := g.of_not_adj (e.injective.ne ne) nadj
    rw [Set.fintypeCard_eq_ncard] at source ⊢
    change (G.neighborSet (e x) ∩ G.neighborSet (e y)).ncard=2 at source
    change (H.neighborSet x ∩ H.neighborSet y).ncard=2
    have eq := ce x y
    unfold c at eq
    omega

/-! ## Attainment by transposition -/

/-- Swapping any two distinct labels deletes exactly 24 edges. -/
theorem swap_distance {G : Graph} (g : Regular G) {x z : V} (ne : x ≠ z) :
    size (G \ G.comap (Equiv.swap x z)) = 24 := by
  let e := Equiv.swap x z
  let H := G.comap e
  let S : Finset V := {x,z}
  let O := Finset.univ \ S
  have fix (i : V) (hi : i ∉ S) : e i = i := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; exact hi (h ▸ Finset.mem_insert_self ..)
    · intro h; subst i; simp [S] at hi
  have inside (i) (hi : i∈S) (j) (hj : j∈S) : ¬(G\H).Adj i j := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [H,e,G.adj_comm]
  have outside (i) (hi : i∉S) (j) (hj : j∉S) : ¬(G\H).Adj i j := by
    simp [H,fix i hi,fix j hj]
  have cross := bipartite_size (G\H) S inside outside
  let f := fun i => (a G x i-a G z i)^2
  have value (i) (hi : i∈O) : hit (G\H) S i = f i := by
    have hS := (Finset.mem_sdiff.mp hi).2
    have he := fix i hS
    change (∑ j∈({x,z} : Finset V), a (G\H) j i) = f i
    rw [Finset.sum_insert (by simpa using ne : x ∉ ({z} : Finset V)),Finset.sum_singleton]
    by_cases ax : G.Adj x i <;> by_cases az : G.Adj z i <;>
      simp [a,H,f,he,e,ax,az]
  have cs : (size (G\H):ℤ) = ∑ i∈O, f i :=
    cross.trans (Finset.sum_congr rfl value)
  have ends : ∑ i∈S, f i = 2*a G x z := by
    have dx : a G x x = 0 := by simp [a]
    have dz : a G z z = 0 := by simp [a]
    rcases a_cases G x z with hp|hp <;> simp [S,ne,f,dx,dz,a_symm G z x,hp]
  have total := Finset.sum_sdiff (f:=f) (Finset.subset_univ S)
  change (∑ i∈O, f i)+(∑ i∈S, f i) = ∑ i, f i at total
  rw [← cs,ends] at total
  have row : ∑ i, f i = 24+2*a G x z := row_distance g ne
  rw [row] at total
  change size (G\H) = 24
  omega

/-- When a Conway graph exists, the threshold 670 is optimal. -/
theorem two_completions_at_669 {G : Graph} (g : Regular G) :
    ∃ B H : Graph, size B = 669 ∧ B ≤ G ∧ B ≤ H ∧ Regular H ∧ G ≠ H := by
  let H := G.comap (Equiv.swap (0 : V) 1)
  have distance : size (G\H) = 24 := swap_distance g (by decide : (0:V) ≠ 1)
  have sharp : size (G ⊓ H) = 669 := by
    have split : size (G⊓H)+size (G\H) = size G := by
      simp only [size,SimpleGraph.edgeSet_inf,SimpleGraph.edgeSet_sdiff]
      exact Set.ncard_inter_add_ncard_sdiff_eq_ncard G.edgeSet H.edgeSet
    rw [regular_size g,distance] at split
    omega
  refine ⟨G⊓H,H,sharp,inf_le_left,inf_le_right,relabel_regular g _,?_⟩
  intro same
  rw [← same] at distance
  simp [size] at distance

/-- A pair of different completions shares at most 669 edges. -/
theorem maximum_overlap {G H : Graph} (g : Regular G) (h : Regular H) (ne : G≠H) :
    size (G⊓H) ≤ 669 := by
  by_contra! large
  exact ne (at_most_one_completion (by omega : 670 ≤ size (G⊓H)) inf_le_left inf_le_right g h)

end ConwayTrade

#print axioms ConwayTrade.support_quadratic
#print axioms ConwayTrade.row_distance
#print axioms ConwayTrade.dense_rows_bound
#print axioms ConwayTrade.support_cost
#print axioms ConwayTrade.minimum_change
#print axioms ConwayTrade.maximum_overlap
#print axioms ConwayTrade.at_most_one_completion
#print axioms ConwayTrade.swap_distance
#print axioms ConwayTrade.two_completions_at_669
