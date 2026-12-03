import OMAReductions.R_oeis_a223733_R1
import research.PrimitiveThreeSquares.SeventeenForms
import research.PrimitiveThreeSquares.TwicePositiveRange
import Mathlib

/-!
# A223733 and class numbers at most sixteen

The three-square formula, Euler's primitive two-square formula, and the
genus divisor are shared with A223734. The table for all orders gives
1555 and 35275 as the largest absolute discriminants when the class
number is at most four and sixteen, respectively. At every eligible
integer from 3503 to 8818, seventeen explicit reduced primitive forms
of discriminant -4n sharpen the latter bound to n≤3502. From 1886 to
3502 a separate finite certificate exhibits three positive primitive
triples whenever the residue permits a primitive representation.

For the order table see J. Klaise, *Orders in quadratic imaginary fields
of small class number*, page 19. The general genus comparison for these
sequences was suggested by @loisperrigon in A223732 desk note 1051382
and used in the A223732 reduction in PR 187689.
-/

namespace ThreeSquareTwice
open ThreeSquareContent ThreeSquareSymmetry ThreeSquareAxes ThreeSquareOrders
open OMA.S_oeis_a223733

def SmallOrderTable : Prop := ∀ D : ℕ, 0<D →
  (0<classNumber D ∧ classNumber D≤4 → D≤1555) ∧
  (0<classNumber D ∧ classNumber D≤16 → D≤35275)

theorem refined_table (table : SmallOrderTable) {n : ℕ} (hn : 0<n)
    (res : n%4=1 ∨ n%4=2) (small : 0<classNumber (4*n) ∧ classNumber (4*n)≤16) :
    n≤3502 := by
  have broad := (table (4*n) (by omega)).2 small
  by_contra! big
  have lower := ThreeSquareFormWitnesses.SeventeenForms.certified n big (by omega) res
  omega

theorem positive_signed {n : ℕ} (hp : 0<(reps n).ncard) : 0<(nonzeroSigned n).ncard := by
  have fin : (reps n).Finite := rep_finite n
  obtain ⟨⟨x,y,z⟩,h⟩ := (Set.ncard_pos fin).mp hp
  obtain ⟨⟨hx,hxy,hyz⟩,v,c⟩ := (mem_primitive _ _).mp h
  change 0<x at hx; change x≤y at hxy; change y≤z at hyz
  have fy : 0<y := by omega
  have fz : 0<z := by omega
  have mem : ((x:ℤ),(y:ℤ),(z:ℤ)) ∈ nonzeroSigned n := by
    refine ⟨?_,by simpa only [Int.natAbs_natCast] using hx,
      by simpa only [Int.natAbs_natCast] using fy,by simpa only [Int.natAbs_natCast] using fz⟩
    simpa only [signed,Set.mem_ofPred_eq,magnitude,Int.natAbs_natCast] using And.intro v c
  exact (Set.ncard_pos ((signed_finite n).subset fun _ h ↦ h.1)).mpr ⟨_,mem⟩

theorem small_class {h g : ℕ} (div : g∣h) (lo : g<h) (hi : h≤g+8) : h≤16 := by
  have d : g∣h-g := Nat.dvd_sub div dvd_rfl
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) d
  omega

theorem cutoff (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : SmallOrderTable) {n : ℕ} (term : IsTerm n) : n≤3502 := by
  by_cases hn : 3<n
  · have s := gauss n hn
    have p : (reps n).ncard=2 := congrArg ENat.toNat term.2
    have nz := positive_signed (n:=n) (by omega)
    have up := nonzero_bound n
    change (nonzeroSigned n).ncard≤48*(reps n).ncard at up
    have split := signed_count (n:=n) (by omega)
    have bounds : 3*(binary n).ncard<gaussCount n ∧
        gaussCount n≤96+3*(binary n).ncard := by omega
    obtain ⟨lower,upper⟩ := bounds
    by_cases mod4 : n%4=1 ∨ n%4=2
    · have eq : gaussCount n=12*classNumber (4*n) := if_pos mod4
      rw [eq] at lower upper
      apply refined_table table (by omega) mod4
      refine ⟨by omega,?_⟩
      rcases euler n hn mod4 with zero|b
      · omega
      · apply small_class (genera n hn mod4) <;> omega
    · by_cases mod8 : n%8=3
      · have hm : n%4=3 := by omega
        have eq : gaussCount n=24*classNumber n := by simp [gaussCount,mod4,mod8]
        rw [eq] at lower upper s
        rw [←no_zero_at_three_mod_four hm,s] at up
        have bound := (table n (by omega)).1 ⟨by omega,by omega⟩
        omega
      · simp [gaussCount,mod4,mod8] at lower
  · omega

theorem upper_bound (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : SmallOrderTable) {n : ℕ} (term : IsTerm n) : n≤1885 := by
  have top := cutoff gauss euler genera table term
  by_contra! high
  exact ThreeSquareWitnesses.TwicePositiveRange.certified n high top term.2

end ThreeSquareTwice
