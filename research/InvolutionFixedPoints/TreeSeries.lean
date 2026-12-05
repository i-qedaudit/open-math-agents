import DyckStatistics

/-! Generating series for total down-step height and odd starting height
over the entire Catalan family of each size. -/

namespace TreeSeries
noncomputable section
open PowerSeries BinaryTree Finset
open DyckStatistics (falls oddSum)
abbrev Shape := BinaryTree Unit

def series (f : Shape → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ t ∈ treesOfNumNodesEq n, f t

def pair (f g : Shape → ℚ) : Shape → ℚ
  | .nil => 0
  | .node _ a b => f a*g b

theorem series_add (f g : Shape → ℚ) : series (f+g) = series f+series g := by
  ext n; simp [series,sum_add_distrib]

theorem series_sub (f g : Shape → ℚ) : series (f-g) = series f-series g := by
  ext n; simp [series,sum_sub_distrib]

theorem series_pair (f g : Shape → ℚ) : series (pair f g) = X*(series f*series g) := by
  ext n
  cases n with
  | zero => simp [series,pair]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_mul]
    simp only [series,coeff_mk,treesOfNumNodesEq_succ]
    rw [sum_biUnion]
    · apply sum_congr rfl
      rintro ⟨i,j⟩ _
      rw [sum_map,sum_product]
      change (∑ a ∈ treesOfNumNodesEq i, ∑ b ∈ treesOfNumNodesEq j, f a*g b) = _
      rw [sum_mul]
      simp only [mul_sum]
    · simp_rw [Set.PairwiseDisjoint,Set.Pairwise,disjoint_left]
      aesop

def sizeWt (t : Shape) : ℚ := t.numNodes
def heightWt (t : Shape) : ℚ := (falls t).sum
def oddWt (t : Shape) : ℚ := oddSum (falls t)
def catSeries := series (1 : Shape → ℚ)

theorem cat_coeff (n : ℕ) : coeff n catSeries = (catalan n : ℚ) := by
  simp [catSeries,series,treesOfNumNodesEq_card_eq_catalan]

theorem size_coeff (n : ℕ) : coeff n (series sizeWt) = (n:ℚ)*catalan n := by
  rw [series,coeff_mk]
  calc
    _ = ∑ t ∈ treesOfNumNodesEq n, (n : ℚ) := by
      apply sum_congr rfl
      intro t ht
      exact congrArg Nat.cast (mem_treesOfNumNodesEq.mp ht)
    _ = _ := by simp [treesOfNumNodesEq_card_eq_catalan,mul_comm]

theorem size_series : series sizeWt = X*derivative ℚ catSeries := by
  ext n
  cases n with
  | zero => simp [size_coeff]
  | succ n => rw [size_coeff,coeff_succ_X_mul,coeff_derivative,cat_coeff]; push_cast; ring

theorem catalan_equation : catSeries = 1 + X*(catSeries*catSeries) := by
  ext n
  cases n with
  | zero => simp [cat_coeff]
  | succ n =>
    rw [cat_coeff,map_add,coeff_succ_X_mul,coeff_mul,catalan_succ']
    simp [cat_coeff,coeff_one]

theorem height_decomposition :
    heightWt = pair (1+sizeWt) 1 + pair heightWt 1 + pair 1 heightWt := by
  funext t
  cases t with
  | nil => simp [heightWt,falls,pair]
  | node v a b =>
    cases v
    simp only [Pi.add_apply,Pi.one_apply,pair,mul_one,one_mul,heightWt,sizeWt]
    exact_mod_cast DyckStatistics.node_height a b

theorem odd_decomposition :
    oddWt = pair (1+sizeWt) 1 - pair oddWt 1 + pair 1 oddWt := by
  funext t
  cases t with
  | nil => simp [oddWt,oddSum,falls,pair]
  | node v a b =>
    cases v
    simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply,pair,mul_one,one_mul,oddWt,sizeWt]
    have h : (oddSum (falls (a △ b)) : ℚ) + oddSum (falls a) =
        1 + (a.numNodes : ℚ) + oddSum (falls b) := by
      exact_mod_cast DyckStatistics.node_odd a b
    linarith

def marked := catSeries + X*derivative ℚ catSeries

theorem odd_equation : series oddWt = X*catSeries*marked := by
  have h := congrArg series odd_decomposition
  simp only [series_add,series_sub,series_pair,size_series,show series 1 = catSeries by rfl] at h
  rw [h]
  unfold marked
  ring

theorem height_equation : series heightWt = X*catSeries*marked + 2*X*catSeries*series heightWt := by
  have h := congrArg series height_decomposition
  simp only [series_add,series_pair,size_series,show series 1 = catSeries by rfl] at h
  conv_lhs => rw [h]
  unfold marked
  ring

end
end TreeSeries
