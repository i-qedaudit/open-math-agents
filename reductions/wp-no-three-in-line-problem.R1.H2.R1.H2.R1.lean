import OMAReductions.R_wp_no_three_in_line_problem_R1_H2_R1

-- Reduction wp-no-three-in-line-problem.R1.H2.R1.H2.R1 of step wp-no-three-in-line-problem.R1.H2.R1.H2
-- Credit: @i-qedaudit

/-!
The all-rectangle branch is the finiteness conjecture in Achim Flammenkamp's
*Four-cycles in no-three-in-line configurations* (30 June 2026).
For a longer alternating circuit, cut out its complete row orbit. The two
parts use disjoint rows and disjoint columns. Each part can be tested for
collinear triples of its own. The remaining obstruction is precisely a
secant of one part passing through a marked point of the other.
-/

namespace OMA.R_wp_no_three_in_line_problem_R1_H2_R1_H2_R1

open OMA.S_wp_no_three_in_line_problem

/-- A fixed-point-free involution pairs the rows. A column permutation
pairs their columns, and each pair contributes all four corners. -/
def H1 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p : Equiv.Perm (Fin n)) (r : Fin n → Fin n),
    (∀ i, r i ≠ i) → (∀ i, r (r i) = i) →
    ¬ NoThreeInLine (Finset.univ.biUnion fun i =>
      {(i, p i), (r i, p i), (i, p (r i)), (r i, p (r i))})

/-- Within one alternating circuit longer than a rectangle,
and within its nonempty complement, assume there are no collinear triples.
A secant from one side must contain a point of the other, on large grids. -/
def H2 : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p f : Equiv.Perm (Fin n)) (A : Finset (Fin n)),
    (∀ i, f i ≠ i) → (∃ b, b ∉ A) → (∀ i, i ∈ A ↔ f i ∈ A) →
    (∀ i ∈ A, ∀ j ∈ A, f.SameCycle i j) →
    (∃ a ∈ A, f (f a) ≠ a) →
    let S := (Finset.univ.image fun i => (i,p i)) ∪ (Finset.univ.image fun i => (i,p (f i)))
    let X := S.filter fun u => u.1 ∈ A
    let Y := S.filter fun u => u.1 ∉ A
    NoThreeInLine X → NoThreeInLine Y →
    (∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ∃ z ∈ Y, Collinear3 x y z) ∨
    (∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ∃ z ∈ X, Collinear3 x y z)

theorem restrict_grid {n : ℕ} {T S : Finset (Fin n × Fin n)} (h : NoThreeInLine S)
    (hsub : T ⊆ S) : NoThreeInLine T :=
  fun x hx y hy z hz => h x (hsub hx) y (hsub hy) z (hsub hz)

theorem exclude_secant {n : ℕ} {X Y S : Finset (Fin n × Fin n)} (h : NoThreeInLine S)
    (hX : X ⊆ S) (hY : Y ⊆ S) (hdis : Disjoint X Y) :
    ¬ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ∃ z ∈ Y, Collinear3 x y z := by
  rintro ⟨x,hx,y,hy,hxy,z,hz,hcol⟩
  have sep {u v : Fin n × Fin n} (hu : u ∈ X) (hv : v ∈ Y) : u ≠ v :=
    fun e => Finset.disjoint_left.mp hdis hu (e.symm ▸ hv)
  exact h x (hX hx) y (hX hy) z (hY hz) hxy (sep hx hz) (sep hy hz) hcol

theorem rectangle_corners {n : ℕ} (p q : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (h : ∀ i, p (f i) = q i) (hff : ∀ i, f (f i) = i) :
    (Finset.univ.biUnion fun i => {(i,p i), (f i,p i), (i,p (f i)), (f i,p (f i))}) ⊆
      (Finset.univ.image fun i => (i,p i)) ∪ (Finset.univ.image fun i => (i,q i)) := by
  have hp (i : Fin n) : (i,p i) ∈ Finset.univ.image (fun j => (j,p j)) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hq (i : Fin n) : (i,q i) ∈ Finset.univ.image (fun j => (j,q j)) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  intro u hu
  obtain ⟨i, _, hu⟩ := Finset.mem_biUnion.mp hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact Finset.mem_union_left _ (hp i)
  · apply Finset.mem_union_right
    have eq : q (f i) = p i := (h (f i)).symm.trans (congrArg p (hff i))
    rw [← eq]
    exact hq _
  · exact Finset.mem_union_right _ (h i ▸ hq i)
  · exact Finset.mem_union_left _ (hp (f i))

theorem main : H1 → H2 → OMA.R_wp_no_three_in_line_problem_R1_H2_R1.H2 := by
  classical
  rintro ⟨N₁,h₁⟩ ⟨N₂,h₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn p q hdis hcycle hgrid
  let f : Equiv.Perm (Fin n) := q.trans p.symm
  have hf (i : Fin n) : p (f i) = q i := p.apply_symm_apply _
  have hmove (i : Fin n) : f i ≠ i := fun e => hdis i ((congrArg p e).symm.trans (hf i))
  by_cases hff : ∀ i, f (f i) = i
  · exact h₁ n (le_trans (le_max_left _ _) hn) p f hmove hff
      (restrict_grid hgrid (rectangle_corners p q f hf hff))
  obtain ⟨a,ha⟩ := not_forall.mp hff
  have outside : ∃ b, ¬ f.SameCycle a b := by
    by_contra! hall
    exact hcycle ⟨a, hmove a, fun {b} _ => hall b⟩
  obtain ⟨b,hb⟩ := outside
  let A := Finset.univ.filter fun j => f.SameCycle a j
  have memA (i : Fin n) : i ∈ A ↔ f.SameCycle a i := by simp [A]
  have invariant (i : Fin n) : i ∈ A ↔ f i ∈ A := by
    rw [memA, memA, Equiv.Perm.sameCycle_apply_right]
  let S := (Finset.univ.image fun i => (i,p i)) ∪ (Finset.univ.image fun i => (i,p (f i)))
  let X := S.filter fun u => u.1 ∈ A
  let Y := S.filter fun u => u.1 ∉ A
  have hS : NoThreeInLine S := by simpa only [S, hf] using hgrid
  have subX : X ⊆ S := Finset.filter_subset _ _
  have subY : Y ⊆ S := Finset.filter_subset _ _
  have sep : Disjoint X Y := Finset.disjoint_left.mpr
    fun _ hx hy => (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have crossing := h₂ n (le_trans (le_max_right _ _) hn) p f A hmove
    ⟨b, fun h => hb ((memA b).mp h)⟩ invariant
    (fun i hi j hj => ((memA i).mp hi).symm.trans ((memA j).mp hj))
    ⟨a,(memA a).mpr (Equiv.Perm.SameCycle.refl f a),ha⟩
    (restrict_grid hS subX) (restrict_grid hS subY)
  exact crossing.elim (exclude_secant hS subX subY sep) (exclude_secant hS subY subX sep.symm)

end OMA.R_wp_no_three_in_line_problem_R1_H2_R1_H2_R1
