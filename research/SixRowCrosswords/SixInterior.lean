import SixPairs
import SixSaturated
import SixTotals

/-! Sum the interior black cells of the central rows over the pairs of potential separators. -/
namespace SixInterior
open Finset FerlandBounds SixSaturated SixTotals SixPairs SixCrossings
open WeakGrid (Board transpose)
open WeakLines (count)

def ink (n : ℕ) (g : Board) (j : ℕ) :=
  if 0 < j ∧ j+1 < n then dark (g 2 j)+dark (g 3 j) else 0

theorem sum_ink (n : ℕ) (g : Board) : (∑ j ∈ range n, ink n g j)=
    (interiorBlacks n (g 2)).card+(interiorBlacks n (g 3)).card := by
  rw [interiorBlacks,interiorBlacks,card_filter,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : 0 < j ∧ j+1<n
  · cases h2 : g 2 j <;> cases h3 : g 3 j <;> simp [ink,dark,h,h2,h3]
  · by_cases left : 0 < j
    · have right : ¬j+1<n := fun r => h ⟨left,r⟩
      simp [ink,right]
    · simp [ink,left]

theorem block_bound {b : ℕ} (hb : 1 ≤ b) (f : ℕ → ℕ)
    (first : f 0=0) (last : f (4*b-1)=0)
    (white : ∀ i<4*b, i%4=1 ∨ i%4=2 → f i=0)
    (pair : ∀ t, 1 ≤ t → t<b → f (4*t-1)+f (4*t) ≤ 1) :
    (∑ i ∈ range (4*b), f i) ≤ b-1 := by
  have partial_sum (t : ℕ) (tb : t<b) : (∑ i ∈ range (4*t+1), f i) ≤ t := by
    induction t with
    | zero => simp [first]
    | succ t ih =>
      have h := ih (by omega)
      have z1 := white (4*t+1) (by omega) (by omega)
      have z2 := white (4*t+2) (by omega) (by omega)
      have p := pair (t+1) (by omega) tb
      rw [show 4*(t+1)-1=4*t+3 by omega,show 4*(t+1)=4*t+4 by omega] at p
      change (∑ i ∈ range (4*t+1+1+1+1+1), f i) ≤ t+1
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
      omega
  obtain ⟨t,rfl⟩ : ∃ t, b=t+1 := ⟨b-1,by omega⟩
  have h := partial_sum t (by omega)
  have z1 := white (4*t+1) (by omega) (by omega)
  have z2 := white (4*t+2) (by omega) (by omega)
  rw [show 4*(t+1)-1=4*t+3 by omega] at last
  change (∑ i ∈ range (4*t+1+1+1+1), f i) ≤ t+1-1
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  omega

theorem central_runs {b u : ℕ} {g : Board} (ok : Rules 6 (4*b) g) (hb : 1 ≤ b) (small : u<3)
    (sat : count (4*b) (g u)=b) : count (4*b) (g 2)+count (4*b) (g 3) ≤ b+1 := by
  have low := ok.three.1 u (by omega)
  have high := ok.three.1 (5-u) (by omega)
  have other : count (4*b) (g (5-u))=b := (SixReversal.paired ok (by omega)).trans sat
  have regular (j : ℕ) (jb : j<4*b) (phase : j%4=1 ∨ j%4=2) : ink (4*b) g j=0 := by
    have both := away ok small jb (ordinary_white low sat jb phase) (ordinary_white high other jb phase)
    simp [ink,dark,both.1,both.2]
  have pair (t : ℕ) (pos : 1 ≤ t) (tb : t<b) : ink (4*b) g (4*t-1)+ink (4*b) g (4*t) ≤ 1 := by
    have left : cell 6 (4*b) g (u,4*t-2) :=
      ⟨by dsimp; omega,by dsimp; omega,ordinary_white low sat (by dsimp; omega) (by dsimp; omega)⟩
    have right : cell 6 (4*b) g (u,4*t+1) :=
      ⟨by dsimp; omega,by dsimp; omega,ordinary_white low sat (by dsimp; omega) (by dsimp; omega)⟩
    have cross := board_crosses (k:=4*t-1) ok left right (by omega) (by omega)
    rw [show 4*t-1+1=4*t by omega] at cross
    have cap := central_pair (a:=transpose g (4*t-1)) (b:=transpose g (4*t))
      (ha:=ok.three.2 _ (by omega)) (hb:=ok.three.2 _ (by omega)) cross small (v:=5-u)
      (by omega) (by omega) (pair_black low sat pos tb) (pair_black high other pos tb)
    simp only [transpose] at cap
    rw [ink,ink,if_pos (by omega),if_pos (by omega)]
    omega
  have total := block_bound hb (ink (4*b) g) (by simp [ink]) (by simp [ink]; omega) regular pair
  rw [sum_ink] at total
  have bound2 := clue_interior (4*b) (g 2)
  have bound3 := clue_interior (4*b) (g 3)
  omega

end SixInterior
