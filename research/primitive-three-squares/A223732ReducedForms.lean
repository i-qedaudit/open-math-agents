import A223732Reduction

namespace A223732ReducedForms

abbrev Triple := ℕ × ℤ × ℕ

def Reduced (D : ℕ) (f : Triple) : Prop :=
  0 < f.1 ∧ f.2.1.natAbs ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
  ((f.2.1.natAbs = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1) ∧
  D + f.2.1.natAbs^2 = 4*f.1*f.2.2 ∧ f.1.gcd (f.2.1.natAbs.gcd f.2.2) = 1

instance (D : ℕ) (f : Triple) : Decidable (Reduced D f) := by
  unfold Reduced
  infer_instance

def bound (D : ℕ) : ℕ := (D / 3).sqrt

def decode (D : ℕ) (k : ℕ × ℕ) : Triple :=
  let b := (k.2 : ℤ) - bound D
  (k.1, b, (D+b.natAbs^2)/(4*k.1))

def representatives (D : ℕ) : Finset Triple :=
  (((Finset.range (bound D + 1)).product (Finset.range (2 * bound D + 1))).filter
    (fun k => Reduced D (decode D k))).image (decode D)

theorem mem_representatives (D : ℕ) (f : Triple) :
    f ∈ representatives D ↔ Reduced D f := by
  constructor
  · rintro h
    obtain ⟨k, hmem, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hmem).2
  · rcases f with ⟨a,b,c⟩
    intro hv
    have hdata := hv
    obtain ⟨ha,hba,hac,_,hdisc,_⟩ := hdata
    change 0 < a at ha
    change b.natAbs ≤ a at hba
    change a ≤ c at hac
    change D + b.natAbs^2 = 4*a*c at hdisc
    have h1 := Nat.pow_le_pow_left hba 2
    have h2 := Nat.mul_le_mul_left a hac
    have h3 : 3*a^2 ≤ D := by nlinarith
    have hab : a ≤ bound D := Nat.le_sqrt.mpr ( (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      (by nlinarith only [h3]) )
    have hbabs : |b| ≤ (bound D : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hba.trans hab
    obtain ⟨hbl,hbu⟩ := abs_le.mp hbabs
    let j := (b + (bound D : ℤ)).toNat
    have hj : (j : ℤ) = b + bound D := Int.toNat_of_nonneg (by omega)
    have heqb : (j : ℤ) - bound D = b := by omega
    have hjbound : j < 2 * bound D + 1 := by omega
    have hdec : decode D (a,j) = (a,b,c) := by
      simp only [decode, heqb, hdisc]
      rw [Nat.mul_div_cancel_left c (show 0 < 4*a by omega)]
    apply Finset.mem_image.mpr
    refine ⟨(a,j), Finset.mem_filter.mpr ⟨?_, hdec ▸ hv⟩, hdec⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hjbound⟩

theorem class_number (D : ℕ) :
    Nat.card {f : Triple // Reduced D f} = (representatives D).card := by
  have hs : {f : Triple | Reduced D f} = (representatives D : Set Triple) := by
    ext f
    exact (mem_representatives D f).symm
  change Nat.card ↥{f : Triple | Reduced D f} = _
  rw [Nat.card_coe_set_eq, hs, Set.ncard_coe_finset]

end A223732ReducedForms
