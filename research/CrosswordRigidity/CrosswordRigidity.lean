import RigidityOnly
import RigidityDistinct
import RigidityWords
import RigidityConnected
import RigidityCheaters

/-! The thirty-two optimal labeled rectangles, their black counts and their common normalized form. -/
namespace CrosswordRigidity
open RigidityDesign RigidityFinite RigidityWords RigidityCounts RigidityCheaters
open BlackBands BlackLower FerlandBounds RectGrid
open WeakGrid (Board transpose)

abbrev Picture (h w : ℕ) := Fin h → Fin w → Bool
def picture (h w : ℕ) (g : Board) : Picture h w := fun i j => g i j
def Optimal (h w : ℕ) (g : Board) := Rules h w g ∧ IsGreatest (scores h w) (clues h w g)
def winners (h w : ℕ) : Set (Picture h w) := {b | ∃ g : Board, Optimal h w g ∧ picture h w g=b}
def design (r s : ℕ) (k : Fin 32) := picture (dim r) (dim s) (grid (dim r) (dim s) k)

theorem models_optimal {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (k : Fin 32) :
    Optimal (dim r) (dim s) (grid (dim r) (dim s) k) := by
  let g := grid (dim r) (dim s) k
  have row {i : ℕ} (hi : i<dim r) :
      RectLines.Minimum 3 (dim s) (g i) ∧ WeakLines.count (dim s) (g i)=s+1 := by
    obtain ⟨v,hv,fits⟩ := row_shapes k ⟨_,tag_lt (by unfold dim; omega) hi⟩
    exact legal_line hs hv fits
  have col {j : ℕ} (hj : j<dim s) :
      RectLines.Minimum 3 (dim r) (transpose g j) ∧ WeakLines.count (dim r) (transpose g j)=r+1 := by
    obtain ⟨v,hv,fits⟩ := col_shapes k ⟨_,tag_lt (by unfold dim; omega) hj⟩
    exact legal_line hr hv fits
  have score : clues (dim r) (dim s) g=target (r+1) (s+1) := by
    rw [dim_side,dim_side]
    apply attains
    · simpa only [←dim_side] using fun i (hi : i<dim r) => (row hi).2
    · simpa only [←dim_side] using fun j (hj : j<dim s) => (col hj).2
  refine ⟨⟨⟨fun _ hi => (row hi).1,fun _ hj => (col hj).1⟩,grid_turn hr hs k.isLt,
    RigidityConnected.connected hr hs k.isLt⟩,?_⟩
  change IsGreatest _ (clues _ _ g)
  rw [score,dim_side,dim_side]
  exact FerlandRectangles.greatest (by omega) (by omega)

theorem classification {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    winners (dim r) (dim s)=Set.range (design r s) := by
  ext b
  constructor
  · rintro ⟨g,valid,rfl⟩
    obtain ⟨k,hk,eq⟩ := RigidityOnly.optimal_is_design hr hs valid.1 valid.2
    exact ⟨⟨k,hk⟩,funext (fun i => funext (fun j => (eq _ i.isLt _ j.isLt).symm))⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,models_optimal hr hs k,rfl⟩

theorem injective {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : Function.Injective (design r s) := by
  intro k l eq
  apply RigidityDistinct.distinct hr hs
  intro i hi j hj
  exact congrFun (congrFun eq ⟨i,hi⟩) ⟨j,hj⟩

theorem cardinality {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : Nat.card (winners (dim r) (dim s))=32 := by
  rw [classification hr hs]
  exact (Nat.card_congr (Equiv.ofInjective _ (injective hr hs))).symm.trans (Nat.card_fin 32)

theorem exactly_thirty_two {h w : ℕ} (hh : 10 ≤ h) (hw : 10 ≤ w) (rh : h%4=2) (rw : w%4=2) :
    Nat.card (winners h w)=32 := by
  obtain ⟨r,hr,rfl⟩ : ∃ r, 1 ≤ r ∧ h=dim r := ⟨(h-6)/4,by omega,by unfold dim; omega⟩
  obtain ⟨s,hs,rfl⟩ : ∃ s, 1 ≤ s ∧ w=dim s := ⟨(w-6)/4,by omega,by unfold dim; omega⟩
  exact cardinality hr hs

theorem square_normal_form {r : ℕ} (hr : 1 ≤ r) {g : Board} (opt : Optimal (dim r) (dim r) g) :
    ∃ k z : Fin 32, Same (dim r) (dim r) g (grid (dim r) (dim r) k) ∧
      ((z:ℕ)=0 ∨ (z:ℕ)=16) ∧ Chain r r k z := by
  obtain ⟨k,hk,eq⟩ := RigidityOnly.optimal_is_design hr hr opt.1 opt.2
  obtain ⟨z,base,path⟩ := normalization hr hr ⟨k,hk⟩
  exact ⟨⟨k,hk⟩,z,eq,base,path⟩

def blackSquares {h w : ℕ} (b : Picture h w) := cells h w (fun i j =>
  if hi : i<h then if hj : j<w then b ⟨i,hi⟩ ⟨j,hj⟩ else false else false)

theorem picture_count (h w : ℕ) (g : Board) : blackSquares (picture h w g)=cells h w g := by
  unfold blackSquares cells
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [picture,Finset.mem_range.mp hi,Finset.mem_range.mp hj]

theorem spectrum {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {b : Picture (dim r) (dim s)}
    (valid : b ∈ winners (dim r) (dim s)) :
    ∃ m ≤ 4, blackSquares b=minimum r s+2*m := by
  rw [classification hr hs] at valid
  obtain ⟨k,rfl⟩ := valid
  exact ⟨pairs k,multiplicities.2 k,(picture_count ..).trans (black_count hr hs k.isLt)⟩

theorem black_multiplicity {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (m : ℕ) :
    Nat.card {b : Picture (dim r) (dim s) // b ∈ winners (dim r) (dim s) ∧
      blackSquares b=minimum r s+2*m}=histogram m := by
  let ks := (Finset.range 32).filter (fun k => pairs k=m)
  have member {k : ℕ} : k ∈ ks ↔ k<32 ∧ pairs k=m := by simp [ks]
  let index (k : ks) : Fin 32 := ⟨k.1,(member.mp k.2).1⟩
  let f (k : ks) := design r s (index k)
  have inj : Function.Injective f := by
    intro k l eq
    exact Subtype.ext (congrArg Fin.val (injective hr hs eq))
  let bucket : Set (Picture (dim r) (dim s)) := {b | b ∈ winners (dim r) (dim s) ∧
      blackSquares b=minimum r s+2*m}
  have equal : bucket=Set.range f := by
    ext b
    constructor
    · rintro ⟨valid,cnt⟩
      rw [classification hr hs] at valid
      obtain ⟨k,rfl⟩ := valid
      have num : blackSquares (design r s k)=minimum r s+2*pairs k :=
        (picture_count ..).trans (black_count hr hs k.isLt)
      have inKs : (k:ℕ) ∈ ks := member.mpr ⟨k.isLt,by omega⟩
      exact ⟨⟨k,inKs⟩,rfl⟩
    · rintro ⟨k,rfl⟩
      refine ⟨?_,?_⟩
      · rw [classification hr hs]
        exact ⟨index k,rfl⟩
      · have same : pairs (index k)=m := (member.mp k.2).2
        change blackSquares (picture _ _ _) = _
        rw [picture_count,black_count hr hs (index k).isLt,same]
  change Nat.card bucket=ks.card
  rw [equal]
  exact (Nat.card_congr (Equiv.ofInjective f inj)).symm.trans (by simp [Nat.card_eq_fintype_card])

theorem thirty_four_square : Nat.card (winners 34 34)=32 := exactly_thirty_two (by decide) (by decide) (by decide) (by decide)

end CrosswordRigidity
