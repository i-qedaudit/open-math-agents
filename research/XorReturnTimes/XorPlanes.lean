import XorDyadic

/-! Coordinate subspaces of finite binary words and their two cosets. -/
namespace XorPlanes
open XorFlags XorDyadic Finset

def plane (bits : Finset ℕ) := bits.powerset.image Finset.equivBitIndices.symm

theorem mem_plane {bits : Finset ℕ} {x : ℕ} : x ∈ plane bits ↔ equivBitIndices x ⊆ bits := by
  constructor
  · rintro hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    rw [Equiv.apply_symm_apply]
    exact mem_powerset.mp hu
  · intro h
    exact mem_image.mpr ⟨_, mem_powerset.mpr h, Equiv.symm_apply_apply _ _⟩

theorem support_bit {i x : ℕ} : i ∈ equivBitIndices x ↔ x.testBit i = true := by simp [equivBitIndices]

theorem plane_card (bits : Finset ℕ) : (plane bits).card = 2 ^ bits.card := by
  rw [plane, card_image_of_injective _ equivBitIndices.symm.injective, card_powerset]

theorem plane_empty : plane ∅ = {0} := by simp [plane, equivBitIndices_symm_apply]

theorem plane_closed (bits : Finset ℕ) : Closed (plane bits) := by
  intro x hx y hy
  apply mem_plane.mpr
  intro i hi
  by_contra missing
  have a : x.testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact missing (mem_plane.mp hx (support_bit.mpr e))
  have b : y.testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact missing (mem_plane.mp hy (support_bit.mpr e))
  have v := support_bit.mp hi
  simp [a, b] at v

theorem plane_insert (bits : Finset ℕ) (r : ℕ) : grow (plane bits) (2 ^ r) = plane (insert r bits) := by
  ext x
  simp only [mem_grow, mem_plane]
  constructor
  · rintro (lo|hi) i h
    · exact mem_insert_of_mem (lo h)
    · by_cases ir : r = i
      · exact mem_insert.mpr (Or.inl ir.symm)
      · apply mem_insert_of_mem
        apply hi
        rw [support_bit, Nat.testBit_xor, Nat.testBit_two_pow_of_ne ir, Bool.xor_false]
        exact support_bit.mp h
  · intro h
    by_cases bit : x.testBit r = true
    · right
      intro i hi
      have v := support_bit.mp hi
      by_cases ir : r = i
      · subst i
        simp [bit] at v
      · have ix : i ∈ equivBitIndices x := by
          rw [support_bit]
          simpa only [Nat.testBit_xor, Nat.testBit_two_pow_of_ne ir, Bool.xor_false] using v
        exact (mem_insert.mp (h ix)).resolve_left (Ne.symm ir)
    · left
      intro i hi
      have ne : i ≠ r := by rintro rfl; exact bit (support_bit.mp hi)
      exact (mem_insert.mp (h hi)).resolve_left ne

theorem translate_mem {s : Finset ℕ} (cl : Closed s) {u : ℕ} (hu : u ∈ s) (x : ℕ) :
    x ^^^ u ∈ s ↔ x ∈ s := by
  exact ⟨fun h => by simpa only [cancel] using cl _ h _ hu, fun h => cl _ h _ hu⟩

theorem change_generator {s : Finset ℕ} (cl : Closed s) {u : ℕ} (hu : u ∈ s) (x : ℕ) :
    grow s x = grow s (x ^^^ u) := by
  ext y
  simp only [mem_grow, ← Nat.xor_assoc, translate_mem cl hu]

theorem commute (s : Finset ℕ) (a b : ℕ) : grow (grow s a) b = grow (grow s b) a := by
  ext x
  simp only [mem_grow]
  rw [show x ^^^ b ^^^ a = x ^^^ a ^^^ b by ac_rfl]
  tauto

theorem coset_card (bits : Finset ℕ) (g : ℕ) :
    (grow (plane bits) g).card = 2 ^ (bits.card + (if equivBitIndices g ⊆ bits then 0 else 1)) := by
  by_cases sub : equivBitIndices g ⊆ bits
  · have eq : grow (plane bits) g = plane bits := by
      ext x
      rw [mem_grow, translate_mem (plane_closed _) (mem_plane.mpr sub), or_self]
    rw [eq, plane_card, if_pos sub, Nat.add_zero]
  · have dis : Disjoint (plane bits) ((plane bits).image (· ^^^ g)) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨y, ly, rfl⟩ := mem_image.mp hy
      have z := plane_closed bits _ ly _ hx
      simp only [Nat.xor_xor_cancel_left] at z
      exact sub (mem_plane.mp z)
    simp only [grow, card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ e => right_cancel e),
      plane_card, if_neg sub, pow_succ]
    omega

end XorPlanes
