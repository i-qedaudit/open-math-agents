import WeakCritical

/-! The total deficit of any eligible square is at least six times m minus four. -/
namespace WeakUpper
open Finset WeakLines WeakGrid WeakSurplus WeakCharges WeakCritical

theorem exterior_cost {m : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g)
    (rows : maxima m g ⊆ ordinary m) (cols : maxima m (transpose g) ⊆ ordinary m) :
    6*m ≤ totalCost m g+4 := by
  let x := (maxima m g).card
  let y := (maxima m (transpose g)).card
  let p := fee m x
  let q := fee m y
  let a := extraTotal m g q
  let b := extraTotal m (transpose g) p
  have tr := legal_transpose h
  have first := balance hm (exterior_fits hm h rows cols)
  have second := balance hm (exterior_fits hm tr cols rows)
  change cost m g+x = size m+3*q+a at first
  change cost m (transpose g)+y = size m+3*p+b at second
  have dim : size m = 4*m-1 := rfl
  have xp : x ≤ m+2+2*p := fee_bound m x
  have yq : y ≤ m+2+2*q := fee_bound m y
  by_contra! failure
  unfold totalCost at failure
  have small : a+b ≤ 1 := by omega
  have peak : x=m+2 ∨ y=m+2 := by
    by_contra! neither
    have hx : x ≤ m+1+3*p := by omega
    have hy : y ≤ m+1+3*q := by omega
    omega
  rcases peak with eq|eq
  · have p0 : p=0 := by dsimp only [p]; rw [eq,fee_at]
    have imposs := critical (f:=q) hm tr cols rows eq
    change 2 ≤ extraTotal m (transpose g) 0 + extraTotal m g q at imposs
    change extraTotal m g q + extraTotal m (transpose g) p ≤ 1 at small
    rw [p0] at small
    omega
  · have q0 : q=0 := by dsimp only [q]; rw [eq,fee_at]
    have imposs := critical (f:=p) hm h rows cols eq
    change extraTotal m g q + extraTotal m (transpose g) p ≤ 1 at small
    rw [q0] at small
    omega

theorem total_deficit {m : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g) :
    6*m ≤ totalCost m g+4 := by
  by_cases row : (maxima m g).Nonempty
  · by_cases col : (maxima m (transpose g)).Nonempty
    · rcases alignment h row col with ⟨r,c⟩ | ⟨r,c⟩
      · exact special_only hm h r c
      · exact exterior_cost hm h r c
    · have bound := empty_rows hm (legal_transpose h) (not_nonempty_iff_eq_empty.mp col)
      rwa [totalCost_transpose] at bound
  · exact empty_rows hm h (not_nonempty_iff_eq_empty.mp row)

def target (m : ℕ) : ℕ := 8*m*(m-1)+4

theorem upper {m : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g) :
    clues (size m) g ≤ target m := by
  have costBound := total_deficit hm h
  have total := score_cost h
  have algebra : 2*(size m*m)+4 = target m+6*m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show size (4+k)=4*k+15 by unfold size; omega, target,
      show 4+k-1=k+3 by omega]
    ring
  omega

end WeakUpper
