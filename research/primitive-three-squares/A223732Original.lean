import A223732SmallClasses
import A223732ClassValues

namespace A223732ReducedForms
open OMA.S_oeis_a223732
open OMA.R_oeis_a223732_R1_H2_R2_H2_R1

-- The 793 computation is due to @prathameshnium. The 427 calculation uses the same bounded search.
theorem unique793 : IsTerm 793 := by
  refine ⟨by decide, Set.encard_eq_one.mpr ⟨(6,9,26), ?_⟩⟩
  ext t
  rcases t with ⟨x,y,z⟩
  constructor
  · rintro ⟨hx,hxy,hyz,he,hg⟩
    have xb : x < 17 := by nlinarith [Nat.pow_le_pow_left hxy 2, Nat.pow_le_pow_left hyz 2]
    have yb : y < 20 := by nlinarith [Nat.pow_le_pow_left hyz 2]
    have zb : z < 29 := by nlinarith
    have finite : ∀ (x : Fin 17) (y : Fin 20) (z : Fin 29), 0 < x.val → x.val ≤ y.val → y.val ≤ z.val →
        x.val^2+y.val^2+z.val^2=793 → Nat.gcd x.val (Nat.gcd y.val z.val)=1 →
        x.val=6 ∧ y.val=9 ∧ z.val=26 := by
      intro x
      fin_cases x <;> decide +kernel
    obtain ⟨rfl,rfl,rfl⟩ := finite ⟨x,xb⟩ ⟨y,yb⟩ ⟨z,zb⟩ hx hxy hyz he hg
    rfl
  · intro ht
    have ht' : (x,y,z) = (6,9,26) := ht
    cases ht'
    norm_num [reps]

theorem unique427 : IsTerm 427 := by
  refine ⟨by decide, Set.encard_eq_one.mpr ⟨(9,11,15), ?_⟩⟩
  ext t
  rcases t with ⟨x,y,z⟩
  constructor
  · rintro ⟨hx,hxy,hyz,he,hg⟩
    have xb : x < 13 := by nlinarith [Nat.pow_le_pow_left hxy 2, Nat.pow_le_pow_left hyz 2]
    have yb : y < 16 := by nlinarith [Nat.pow_le_pow_left hyz 2]
    have zb : z < 21 := by nlinarith
    have finite : ∀ (x : Fin 13) (y : Fin 16) (z : Fin 21), 0 < x.val → x.val ≤ y.val → y.val ≤ z.val →
        x.val^2+y.val^2+z.val^2=427 → Nat.gcd x.val (Nat.gcd y.val z.val)=1 →
        x.val=9 ∧ y.val=11 ∧ z.val=15 := by
      intro x
      fin_cases x <;> decide +kernel
    obtain ⟨rfl,rfl,rfl⟩ := finite ⟨x,xb⟩ ⟨y,yb⟩ ⟨z,zb⟩ hx hxy hyz he hg
    rfl
  · intro ht
    have ht' : (x,y,z) = (9,11,15) := ht
    cases ht'
    norm_num [reps]

/-- Both constants in the positive multiplicity bounds are attained. -/
theorem sharp_constants :
    (IsTerm 793 ∧ Nat.card {f : Triple // Reduced (4*793) f} = 8) ∧
    (IsTerm 427 ∧ Nat.card {f : Triple // Reduced 427 f} = 2) :=
  ⟨⟨unique793, small_class_3172⟩, ⟨unique427, small_class_427⟩⟩

/-- The complete catalogue statement, given the two classical arithmetic identities
and the global class-number bounds. The finite refinement is checked in this package. -/
theorem original_from_global_bounds (hgauss : H1) (hgenus : H2)
    (bounds : ∀ D : ℕ, 0 < Nat.card {f : Triple // Reduced D f} →
      (Nat.card {f : Triple // Reduced D f} ≤ 2 → D ≤ 427) ∧
      (Nat.card {f : Triple // Reduced D f} ≤ 8 → D ≤ 7987)) :
    type_of% @OMA.S_oeis_a223732.main :=
  ⟨unique793, full_upper_bound hgauss hgenus (table_from_global_bounds bounds)⟩

end A223732ReducedForms
