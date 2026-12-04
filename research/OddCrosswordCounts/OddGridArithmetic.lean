import Mathlib

/-! Lattice-path sums for pairs of quadrant diagrams and the central-axis strata. -/
namespace OddGridArithmetic
open Finset

def paths (a b : ℕ) : ℤ := (a+b).choose a

theorem paths_swap (a b : ℕ) : paths a b = paths b a := by
  unfold paths
  rw [Nat.choose_symm_add, Nat.add_comm]

theorem row_sum (a b : ℕ) : (∑ j ∈ range b, paths a j) = ((a+b).choose (a+1) : ℤ) := by
  cases b with
  | zero => simp
  | succ b =>
    have h := Nat.sum_range_add_choose b a
    change (∑ j ∈ range (b+1), (((a+j).choose a : ℕ) : ℤ)) = _
    norm_cast
    calc
      _ = ∑ i ∈ range (b+1), (i+a).choose a := by
        apply sum_congr rfl
        intro i _
        rw [Nat.add_comm a i]
      _ = _ := by simpa only [show b+a+1 = a+(b+1) by omega] using h

theorem rectangle (a b : ℕ) :
    (∑ i ∈ range a, ∑ j ∈ range b, paths i j) = paths a b - 1 := by
  induction a with
  | zero => simp [paths]
  | succ a ih =>
    rw [sum_range_succ,ih,row_sum]
    have pas := Nat.choose_succ_succ (a+b) a
    unfold paths
    rw [show a+1+b = (a+b)+1 by omega]
    have p : ((a+b+1).choose (a+1) : ℤ) = ((a+b).choose a : ℤ) + ((a+b).choose (a+1) : ℤ) := by exact_mod_cast pas
    linarith

theorem weighted_rectangle (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, ((i:ℤ)+j+1)*paths i j) =
    2*(m:ℤ)*((2*m).choose (m+1):ℤ) - (paths m m-1) := by
  have moments : (∑ i ∈ range m, ∑ j ∈ range m, ((i:ℤ)+1)*paths i j) =
      (m:ℤ)*((2*m).choose (m+1):ℤ) := by
    calc
      _ = ∑ i ∈ range m, (m:ℤ)*paths m i := by
        apply sum_congr rfl
        intro i _
        rw [← mul_sum, row_sum, paths_swap m i]
        have rel := Nat.choose_succ_right_eq (i+m) i
        have shifted : i+m-i=m := by omega
        rw [shifted] at rel
        unfold paths
        exact_mod_cast (by nlinarith only [rel] : (i+1)*(i+m).choose (i+1) = m*(i+m).choose i)
      _ = _ := by rw [← mul_sum, row_sum, ← two_mul]
  have other : (∑ i ∈ range m, ∑ j ∈ range m, ((j:ℤ)+1)*paths i j) =
      (m:ℤ)*((2*m).choose (m+1):ℤ) := by
    rw [sum_comm]
    simpa only [paths_swap] using moments
  have eq : (∑ i ∈ range m, ∑ j ∈ range m, ((i:ℤ)+j+1)*paths i j) =
      (∑ i ∈ range m, ∑ j ∈ range m, ((i:ℤ)+1)*paths i j) +
      (∑ i ∈ range m, ∑ j ∈ range m, ((j:ℤ)+1)*paths i j) -
      (∑ i ∈ range m, ∑ j ∈ range m, paths i j) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [eq,moments,other,rectangle]
  ring

/-- The pairs satisfying the two outside length conditions on full white axes. -/
def basePairs (m : ℕ) : ℤ := paths m m + 2*m*((2*m).choose (m+1):ℤ)

theorem base_from_rectangles (m : ℕ) :
    2*paths m m-1 + (∑ i ∈ range m, ∑ j ∈ range m, ((i:ℤ)+j+1)*paths i j)
      = basePairs m := by
  rw [weighted_rectangle]
  unfold basePairs
  ring

theorem edge_sum {t m : ℕ} (hm : t ≤ m) :
    (∑ j ∈ Ico t m, paths m j) =
    ((2*m).choose (m+1):ℤ) - ((m+t).choose (m+1):ℤ) := by
  have split := sum_range_add_sum_Ico (fun j => paths m j) hm
  rw [row_sum,row_sum,← two_mul] at split
  omega

theorem corner_sum {t m : ℕ} (hm : t ≤ m) :
    (∑ i ∈ Ico t m, ∑ j ∈ Ico t m, paths i j) =
    paths m m - 2*paths m t + paths t t := by
  have band (a : ℕ) : (∑ i ∈ Ico t m, ∑ j ∈ range a, paths i j) =
      paths m a - paths t a := by
    have split := sum_range_add_sum_Ico (fun i => ∑ j ∈ range a, paths i j) hm
    rw [rectangle,rectangle] at split
    omega
  have split (i : ℕ) := sum_range_add_sum_Ico (fun j => paths i j) hm
  have both : (∑ i ∈ Ico t m, ∑ j ∈ range t, paths i j) +
      (∑ i ∈ Ico t m, ∑ j ∈ Ico t m, paths i j) =
      ∑ i ∈ Ico t m, ∑ j ∈ range m, paths i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => split i
  rw [band,band,paths_swap t m] at both
  omega

/-- The two possible center colors, single-axis trims and double-axis trims. -/
def byStrata (m t : ℕ) : ℤ :=
  2*basePairs m - 4 + 4*(∑ j ∈ Ico t m, paths m j) +
  2*(∑ i ∈ Ico t m, ∑ j ∈ Ico t m, paths i j) + 3*((m-t:ℕ):ℤ)^2

def closed (m : ℕ) : ℤ :=
  4*((m:ℤ)+1)*paths m m - 4*((m + m/2 + 1).choose (m+1):ℤ) +
  2*paths (m/2) (m/2) + 3*((m-m/2:ℕ):ℤ)^2 - 4

theorem closed_form (m : ℕ) : byStrata m (m/2) = closed m := by
  have h : m/2 ≤ m := by omega
  rw [byStrata, edge_sum h, corner_sum h, basePairs, closed]
  have b := Nat.choose_succ_right_eq (2*m) m
  rw [show 2*m-m=m by omega] at b
  have bp : (((2*m).choose (m+1):ℕ):ℤ)*((m:ℤ)+1) =
      (((2*m).choose m:ℕ):ℤ)*m := by exact_mod_cast b
  have add := Nat.choose_succ_succ (m+m/2) m
  unfold paths
  rw [← two_mul m]
  have addition : (((m+m/2+1).choose (m+1):ℕ):ℤ) =
      ((m+m/2).choose m:ℤ) + ((m+m/2).choose (m+1):ℤ) := by exact_mod_cast add
  linarith only [addition,bp]

end OddGridArithmetic
