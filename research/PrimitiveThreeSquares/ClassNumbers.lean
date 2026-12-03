import research.PrimitiveThreeSquares.Axes
import Mathlib

/-!
# The class-number cutoff for OEIS A223734

For each positive discriminant magnitude D, we count the properly reduced
primitive positive binary quadratic forms of discriminant -D. Repeated
coordinates in a ternary representation are allowed throughout.

The remaining external inputs are stated separately below. Gauss's formula
for primitive representations is equation (4.37) of Paul Pollack's
*Not Always Buried Deep*. The primitive two-square formula is Euler's
two-square theorem, for instance Theorem 6.5 of Jürgen Müller's *Elementary
number theory*. For genus divisibility see section 3 of W. Kohnen,
*On the growth of Fourier coefficients of Siegel cusp forms of degree two*.
For the order discriminant bounds, see the table on page 19 of J. Klaise,
*Orders in quadratic imaginary fields of small class number* (2012).
The counting of signs, permutations and zero coordinates is proved in the
imported modules. For the motivating conjecture see https://oeis.org/A223734 .

https://www.pollack-math.net/NABDofficial.pdf
https://www.math.rwth-aachen.de/homes/Juergen.Mueller/preprints/jm121.pdf
https://doi.org/10.1007/s40687-022-00348-w
https://warwick.ac.uk/fac/cross_fac/complexity/people/students/dtc/students2013/klaise/janis_klaise_ug_report.pdf
-/

namespace ThreeSquareOrders
open ThreeSquareSymmetry ThreeSquareAxes OMA.S_oeis_a223734

abbrev Form := ℕ × ℤ × ℕ

def reducedForms (D : ℕ) : Set Form :=
  {t | 0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
    ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
    t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧ t.2.1.natAbs^2+D=4*t.1*t.2.2}

noncomputable def classNumber (D : ℕ) : ℕ := (reducedForms D).ncard

def genusSize (n : ℕ) : ℕ := 2^((n.primeFactors.erase 2).card)

noncomputable def gaussCount (n : ℕ) : ℕ :=
  if n%4=1 ∨ n%4=2 then 12*classNumber (4*n)
  else if n%8=3 then 24*classNumber n else 0

def GaussPrimitive : Prop := ∀ n : ℕ, 3<n → (signed n).ncard=gaussCount n

def EulerBinary : Prop := ∀ n : ℕ, 3<n → (n%4=1 ∨ n%4=2) →
  (binary n).ncard=0 ∨ (binary n).ncard=4*genusSize n

def GenusDivisibility : Prop := ∀ n : ℕ, 3<n → (n%4=1 ∨ n%4=2) →
  genusSize n ∣ classNumber (4*n)

def OrderTable : Prop := ∀ D : ℕ, 0<D →
  (0<classNumber D ∧ classNumber D≤6 → D≤4075) ∧
  (0<classNumber D ∧ classNumber D≤20 → D≤58843)

theorem binary_convention (n : ℕ) (u : ℤ × ℤ) :
    u ∈ binary n ↔ u.1^2+u.2^2=(n:ℤ) ∧ u.1.natAbs.gcd u.2.natAbs=1 := by
  change (_=n ∧ _=1) ↔ (_=_ ∧ _=1)
  apply and_congr_left
  intro _
  rw [←Nat.cast_inj (R:=ℤ)]
  push_cast
  simp only [sq_abs]

theorem discriminant_convention (D : ℕ) (t : Form) :
    t.2.1.natAbs^2+D=4*t.1*t.2.2 ↔ t.2.1^2-4*(t.1:ℤ)*t.2.2=-(D:ℤ) := by
  rw [←Nat.cast_inj (R:=ℤ)]
  push_cast
  rw [sq_abs]
  omega

theorem forms_finite (D : ℕ) : (reducedForms D).Finite := by
  apply ((Set.finite_le_nat D).prod ((Set.finite_Icc (-(D:ℤ)) D).prod (Set.finite_le_nat D))).subset
  intro t ht
  obtain ⟨ha,hac,hba,_,_,e⟩ := ht
  have b2 := Nat.pow_le_pow_left hba 2
  have a2 : t.1^2≤t.1*t.2.2 := by simpa [pow_two] using Nat.mul_le_mul_left t.1 hac
  have cc : t.2.2≤t.1*t.2.2 := Nat.le_mul_of_pos_left _ ha
  have cD : t.2.2≤D := by nlinarith
  exact ⟨hac.trans cD,int_mem_box (hba.trans (hac.trans cD)),cD⟩

theorem order_bound_from_genus {h k : ℕ} (div : 2^k ∣ h) (lo : 2^k<h)
    (hi : h≤2^k+12) : h≤20 := by
  have dt : 2^k ∣ h-2^k := Nat.dvd_sub div dvd_rfl
  have lb := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dt
  have p12 : 2^k≤12 := by omega
  have k3 : k≤3 := by
    by_contra! big
    have p16 := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have p8 := Nat.pow_le_pow_right (by decide : 0<2) k3
  omega

theorem gauss_bounds (gauss : GaussPrimitive) {n : ℕ} (hn : 3<n) (term : IsTerm n) :
    3*(binary n).ncard<gaussCount n ∧ gaussCount n≤144+3*(binary n).ncard := by
  have split := signed_count (n:=n) (by omega)
  have exactCount := gauss n hn
  have pos := nonzero_of_term term
  have upper := nonzero_bound n
  have p : (reps n).ncard=3 := congrArg ENat.toNat term.2
  omega

theorem cutoff (gauss : GaussPrimitive) (euler : EulerBinary)
    (genera : GenusDivisibility) (table : OrderTable) {n : ℕ} (term : IsTerm n) : n≤14710 := by
  by_cases hn : 3<n
  · obtain ⟨lower,upper⟩ := gauss_bounds gauss hn term
    by_cases mod4 : n%4=1 ∨ n%4=2
    · have eq : gaussCount n=12*classNumber (4*n) := if_pos mod4
      rw [eq] at lower upper
      have pos : 0<classNumber (4*n) := by omega
      have lim : classNumber (4*n)≤20 := by
        rcases euler n hn mod4 with zero|bins
        · omega
        · apply order_bound_from_genus (genera n hn mod4)
          all_goals change _ at bins; unfold genusSize at bins; omega
      have top := (table (4*n) (by omega)).2 ⟨pos,lim⟩
      omega
    · by_cases mod8 : n%8=3
      · have hm : n%4=3 := by omega
        have s := gauss n hn
        have top := at_most_144 hm term
        have eq : gaussCount n=24*classNumber n := by simp [gaussCount,mod4,mod8]
        rw [s,eq] at top
        rw [eq] at lower
        have pos : 0<classNumber n := by omega
        have lim : classNumber n≤6 := by omega
        have bound := (table n (by omega)).1 ⟨pos,lim⟩
        omega
      · simp [gaussCount,mod4,mod8] at lower
  · omega

end ThreeSquareOrders
