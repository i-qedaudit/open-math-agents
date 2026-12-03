import research.PrimitiveThreeSquares.Symmetry
import Mathlib

/-! The three coordinate planes in the sphere of primitive integer representations. -/

namespace ThreeSquareAxes
open ThreeSquareContent ThreeSquareSymmetry OMA.S_oeis_a223734

abbrev ZP := ℤ × ℤ
def binary (n : ℕ) : Set ZP :=
  {t | t.1.natAbs^2+t.2.natAbs^2=n ∧ t.1.natAbs.gcd t.2.natAbs=1}
def slotX (u : ZP) : ZT := (0,u.1,u.2)
def slotY (u : ZP) : ZT := (u.1,0,u.2)
def slotZ (u : ZP) : ZT := (u.1,u.2,0)
def planes (n : ℕ) : Set ZT := (slotX '' binary n) ∪ (slotY '' binary n) ∪ (slotZ '' binary n)

theorem small_coordinate (a : ℕ) : a≤a^2 := by
  have := Nat.zero_le a
  rcases a with _|a
  · decide
  · exact le_self_pow₀ (by omega) (by decide)

theorem int_mem_box {n : ℕ} {x : ℤ} (bound : x.natAbs≤n) : x ∈ Set.Icc (-(n:ℤ)) n := by
  have b : (x.natAbs:ℤ)≤(n:ℤ) := by exact_mod_cast bound
  rw [Int.natCast_natAbs] at b
  exact abs_le.mp b

theorem binary_finite (n : ℕ) : (binary n).Finite := by
  apply ((Set.finite_Icc (-(n:ℤ)) n).prod (Set.finite_Icc (-(n:ℤ)) n)).subset
  intro t ht
  have h := ht.1
  have x := small_coordinate t.1.natAbs
  have y := small_coordinate t.2.natAbs
  exact ⟨int_mem_box (by omega),int_mem_box (by omega)⟩

theorem signed_finite (n : ℕ) : (signed n).Finite := by
  let box := Set.finite_Icc (-(n:ℤ)) n
  apply (box.prod (box.prod box)).subset
  intro t ht
  have h := ht.1
  change t.1.natAbs^2+t.2.1.natAbs^2+t.2.2.natAbs^2=n at h
  have x := small_coordinate t.1.natAbs
  have y := small_coordinate t.2.1.natAbs
  have z := small_coordinate t.2.2.natAbs
  exact ⟨int_mem_box (by omega),int_mem_box (by omega),int_mem_box (by omega)⟩

theorem planes_finite (n : ℕ) : (planes n).Finite :=
  (((binary_finite n).image slotX).union ((binary_finite n).image slotY)).union
    ((binary_finite n).image slotZ)

theorem binary_nonzero {n : ℕ} (hn : 1<n) {t : ZP} (ht : t ∈ binary n) : t.1 ≠ 0 ∧ t.2 ≠ 0 := by
  rcases t with ⟨a,b⟩
  change a.natAbs^2+b.natAbs^2=n ∧ a.natAbs.gcd b.natAbs=1 at ht
  obtain ⟨sum,coprime⟩ := ht
  constructor
  · rintro rfl
    simp only [Int.natAbs_zero,Nat.gcd_zero_left] at coprime
    simp [coprime] at sum
    omega
  · rintro rfl
    simp only [Int.natAbs_zero,Nat.gcd_zero_right] at coprime
    simp [coprime] at sum
    omega

theorem slotX_mem (n : ℕ) (u : ZP) : slotX u ∈ signed n ↔ u∈binary n := by
  simp [slotX,signed,binary,magnitude,value,content]

theorem slotY_mem (n : ℕ) (u : ZP) : slotY u ∈ signed n ↔ u∈binary n := by
  simp [slotY,signed,binary,magnitude,value,content]

theorem slotZ_mem (n : ℕ) (u : ZP) : slotZ u ∈ signed n ↔ u∈binary n := by
  simp [slotZ,signed,binary,magnitude,value,content]

theorem split_signed (n : ℕ) : signed n=nonzeroSigned n ∪ planes n := by
  ext t
  constructor
  · intro ht
    rcases t with ⟨a,b,c⟩
    by_cases ha : a=0
    · subst a; exact Or.inr (Or.inl (Or.inl ⟨(b,c),(slotX_mem n _).mp ht,rfl⟩))
    by_cases hb : b=0
    · subst b; exact Or.inr (Or.inl (Or.inr ⟨(a,c),(slotY_mem n _).mp ht,rfl⟩))
    by_cases hc : c=0
    · subst c; exact Or.inr (Or.inr ⟨(a,b),(slotZ_mem n _).mp ht,rfl⟩)
    exact Or.inl ⟨ht,Int.natAbs_pos.mpr ha,Int.natAbs_pos.mpr hb,Int.natAbs_pos.mpr hc⟩
  · rintro (h|((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩))
    · exact h.1
    · exact (slotX_mem n _).mpr hu
    · exact (slotY_mem n _).mpr hu
    · exact (slotZ_mem n _).mpr hu

theorem disjoint_nonzero_planes (n : ℕ) : Disjoint (nonzeroSigned n) (planes n) := by
  apply Set.disjoint_left.mpr
  rintro t ht ((⟨u,_,rfl⟩|⟨u,_,rfl⟩)|⟨u,_,rfl⟩)
  · simpa [slotX] using ht.2.1
  · simpa [slotY] using ht.2.2.1
  · simpa [slotZ] using ht.2.2.2

theorem planes_count {n : ℕ} (hn : 1<n) : (planes n).ncard=3*(binary n).ncard := by
  have ix : Function.Injective slotX := fun a b h ↦ by
    simpa [slotX] using congrArg Prod.snd h
  have iy : Function.Injective slotY := fun a b h ↦ by
    exact Prod.ext (congrArg (fun v : ZT ↦ v.1) h) (congrArg (fun v : ZT ↦ v.2.2) h)
  have iz : Function.Injective slotZ := fun a b h ↦ by
    exact Prod.ext (congrArg (fun v : ZT ↦ v.1) h) (congrArg (fun v : ZT ↦ v.2.1) h)
  have xy : Disjoint (slotX '' binary n) (slotY '' binary n) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨u,_,rfl⟩ ⟨v,hv,eq⟩
    exact (binary_nonzero hn hv).1 (congrArg Prod.fst eq)
  have xz : Disjoint (slotX '' binary n) (slotZ '' binary n) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨u,_,rfl⟩ ⟨v,hv,eq⟩
    exact (binary_nonzero hn hv).1 (congrArg Prod.fst eq)
  have yz : Disjoint (slotY '' binary n) (slotZ '' binary n) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨u,_,rfl⟩ ⟨v,hv,eq⟩
    exact (binary_nonzero hn hv).2 (congrArg (fun v : ZT ↦ v.2.1) eq)
  have f := binary_finite n
  rw [planes,Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨xz,yz⟩)
    ((f.image slotX).union (f.image slotY)) (f.image slotZ),
    Set.ncard_union_eq xy (f.image slotX) (f.image slotY),Set.ncard_image_of_injective _ ix,Set.ncard_image_of_injective _ iy,Set.ncard_image_of_injective _ iz]
  omega

theorem signed_count {n : ℕ} (hn : 1<n) :
    (signed n).ncard=(nonzeroSigned n).ncard+3*(binary n).ncard := by
  have f : (nonzeroSigned n).Finite := (signed_finite n).subset fun _ h ↦ h.1
  rw [split_signed,Set.ncard_union_eq (disjoint_nonzero_planes n) f (planes_finite n),planes_count hn]

theorem nonzero_of_term {n : ℕ} (term : IsTerm n) : 0<(nonzeroSigned n).ncard := by
  have rn : (reps n).Nonempty := Set.nonempty_of_encard_ne_zero (by rw [term.2]; decide)
  obtain ⟨⟨x,y,z⟩,h⟩ := rn
  obtain ⟨⟨hx,hxy,hyz⟩,v,c⟩ := (mem_primitive _ _).mp h
  change 0<x at hx; change x≤y at hxy; change y≤z at hyz
  have fy : 0<y := by omega
  have fz : 0<z := by omega
  have mem : ((x:ℤ),(y:ℤ),(z:ℤ)) ∈ nonzeroSigned n := by
    change _ ∈ signed n ∧ _
    refine ⟨?_,by simpa only [Int.natAbs_natCast] using hx,by simpa only [Int.natAbs_natCast] using fy,by simpa only [Int.natAbs_natCast] using fz⟩
    simpa only [signed,Set.mem_ofPred_eq,magnitude,Int.natAbs_natCast] using And.intro v c
  exact (Set.ncard_pos ((signed_finite n).subset (fun _ h ↦ h.1))).mpr ⟨_,mem⟩

end ThreeSquareAxes
