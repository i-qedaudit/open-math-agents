import RectCritical

/-! The universal upper bound on a rectangle with independently varying side lengths. -/
namespace RectUpper
open Finset RectResidues RectLines RectGrid RectSurplus RectCharges RectCritical
open WeakGrid (Board transpose)

theorem outside_cost {k r c : ℕ} {g : Board} (er : Eligible k r) (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) (rows : maxima k r c g ⊆ ordinary k r)
    (cols : maxima k c r (transpose g) ⊆ ordinary k c) : k*(r+c)+2 ≤ totalCost k r c g := by
  let x := (maxima k r c g).card
  let y := (maxima k c r (transpose g)).card
  have tr := legal_transpose h
  obtain ⟨q,fq,cy⟩ := exterior_charge er h rows cols
  obtain ⟨p,fp,cx⟩ := exterior_charge ec tr cols rows
  change x+p ≤ r+k+k*p at cx
  change y+q ≤ c+k+k*q at cy
  have a := balance er.2.1 fq
  have b := balance ec.2.1 fp
  change cost k r c g+x = span k r + k*q + extraTotal k r c g q at a
  change cost k c r (transpose g)+y = span k c + k*p + extraTotal k c r (transpose g) p at b
  have dims := span_sum k r c
  by_contra! impossible
  unfold totalCost at impossible
  have small : extraTotal k r c g q + extraTotal k c r (transpose g) p ≤ 1 := by omega
  have peak : (p=0 ∧ x=r+k) ∨ (q=0 ∧ y=c+k) := by
    by_contra! neither
    have strict (z t d : ℕ) (cap : z+d ≤ t+k+k*d) (away : d=0 → z ≠ t+k) :
        z+1 ≤ t+k+k*d := by
      by_cases dz : d=0
      · subst d
        have ne := away rfl
        simp only [Nat.add_zero,Nat.mul_zero] at cap ⊢
        omega
      · omega
    have xx := strict x r p cx neither.1
    have yy := strict y c q cy neither.2
    omega
  rcases peak with ⟨rfl,eq⟩|⟨rfl,eq⟩
  · have req := critical (f:=q) ec er tr cols rows eq
    change 2 ≤ extraTotal k c r (transpose g) 0 + extraTotal k r c g q at req
    omega
  · have req := critical (f:=p) er ec h rows cols eq
    omega

theorem total_deficit {k r c : ℕ} {g : Board} (er : Eligible k r) (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) : k*(r+c)+2 ≤ totalCost k r c g := by
  by_cases row : (maxima k r c g).Nonempty
  · by_cases col : (maxima k c r (transpose g)).Nonempty
    · rcases alignment h row col with ⟨rs,cs⟩|⟨ro,co⟩
      · exact special_only er ec h rs cs
      · exact outside_cost er ec h ro co
    · have bound := empty_rows ec er (legal_transpose h) (not_nonempty_iff_eq_empty.mp col)
      rwa [cost_transpose,Nat.add_comm c r] at bound
  · exact empty_rows er ec h (not_nonempty_iff_eq_empty.mp row)

def target (k r c : ℕ) : ℕ := 2*(k+1)*r*c + (k+1)*(r+c) + 2*(k-1)

theorem upper {k r c : ℕ} {g : Board} (er : Eligible k r) (ec : Eligible k c)
    (h : Legal k (span k r) (span k c) g) : clues (span k r) (span k c) g ≤ target k r c := by
  have lower := total_deficit er ec h
  have score := score_cost h
  have algebra : span k r*(c+1)+span k c*(r+1)=target k r c+(k*(r+c)+2) := by
    obtain ⟨v,eq⟩ := Nat.exists_eq_add_of_le er.1
    rw [eq,target,show 2+v-1=v+1 by omega]
    unfold span
    ring
  omega

end RectUpper
