import LiftBags

/-! Counts below a threshold in an increasing, coordinatewise sum of two rows. -/
namespace DyadicFixedRank
open LiftCore

def upto (t : ℤ) (u : Word) : ℕ := u.countP (fun d => decide (d ≤ t))

theorem rank_iff {u : Word} (ord : u.Pairwise (· ≤ ·)) (t : ℤ) {i : ℕ} (hi : i < u.length) :
    i < upto t u ↔ u[i] ≤ t := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a u ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ord
    by_cases yes : a ≤ t
    · have step : upto t (a::u)=upto t u+1 := by simp [upto,yes]
      cases i with
      | zero => simp [step,yes]
      | succ i => simpa [step] using ih tail (i:=i) (by simpa using hi)
    · have zero : upto t u=0 := by
        apply List.countP_eq_zero.mpr
        intro b hb
        have := first b hb
        simp only [decide_eq_true_eq]
        omega
      have none : ¬(a::u)[i] ≤ t := by
        have mem := List.getElem_mem (l:=a::u) (n:=i) hi
        rcases List.mem_cons.mp mem with eq|h
        · omega
        · have := first _ h
          omega
      have empty : upto t (a::u)=0 := calc
        _ = upto t u := by simp [upto,yes]
        _ = 0 := zero
      simp [empty,none]

theorem ordered_sums {u v : Word} (ou : u.Pairwise (· ≤ ·)) (ov : v.Pairwise (· ≤ ·)) :
    (List.zipWith (· + ·) u v).Pairwise (· ≤ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  simp only [List.getElem_zipWith]
  exact add_le_add
    (List.pairwise_iff_getElem.mp ou i j (List.lt_length_left_of_zipWith hi) (List.lt_length_left_of_zipWith hj) ij)
    (List.pairwise_iff_getElem.mp ov i j (List.lt_length_right_of_zipWith hi) (List.lt_length_right_of_zipWith hj) ij)

theorem lower {u v : Word} (ou : u.Pairwise (· ≤ ·)) (ov : v.Pairwise (· ≤ ·)) (a b : ℤ) :
    min (upto a u) (upto b v) ≤ upto (a+b) (List.zipWith (· + ·) u v) := by
  let w := List.zipWith (· + ·) u v
  let i := upto (a+b) w
  by_contra! bad
  have li : i < min (upto a u) (upto b v) := bad
  obtain ⟨x,y⟩ := lt_min_iff.mp li
  have hu : i < u.length := x.trans_le List.countP_le_length
  have hv : i < v.length := y.trans_le List.countP_le_length
  have hw : i < w.length := by simpa [w] using lt_min hu hv
  have xx := (rank_iff ou a hu).mp x
  have yy := (rank_iff ov b hv).mp y
  have sum : w[i] ≤ a+b := by simp only [w,List.getElem_zipWith]; omega
  exact (lt_irrefl i) ((rank_iff (ordered_sums ou ov) (a+b) hw).mpr sum)

theorem upper {u v : Word} (ou : u.Pairwise (· ≤ ·)) (ov : v.Pairwise (· ≤ ·)) (a b : ℤ) :
    upto (a+b+1) (List.zipWith (· + ·) u v) ≤ max (upto a u) (upto b v) := by
  let w := List.zipWith (· + ·) u v
  let i := max (upto a u) (upto b v)
  by_contra! bad
  have li : i < upto (a+b+1) w := bad
  have hw : i < w.length := li.trans_le List.countP_le_length
  have hu : i < u.length := List.lt_length_left_of_zipWith hw
  have hv : i < v.length := List.lt_length_right_of_zipWith hw
  have x : ¬ u[i] ≤ a := fun h => (not_lt_of_ge (le_max_left _ _)) ((rank_iff ou a hu).mpr h)
  have y : ¬ v[i] ≤ b := fun h => (not_lt_of_ge (le_max_right _ _)) ((rank_iff ov b hv).mpr h)
  have sum := (rank_iff (ordered_sums ou ov) (a+b+1) hw).mp li
  simp only [w,List.getElem_zipWith] at sum
  omega

theorem count_at (u : Word) (t : ℤ) : upto (t-1) u+u.count t=upto t u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [upto,List.countP_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq] at ih ⊢
    split_ifs <;> omega

end DyadicFixedRank
