import OddFrameModels
import OddFrameInk

/-! A complete list of the six-row clue-optimal pictures at widths congruent to one modulo four. -/
namespace OddWidthCrosswords
open OddFrameModels OddFrameProfile OddFrameData OddFrameInk OddBandChains CrosswordRigidity

theorem ink {s : ℕ} {p : ℕ × ℕ} (hp : p ∈ labels s) : blackSquares (grid s p)=6*s+2*weight s p := by
  rw [grid,picture_count]
  exact model_ink (model_valid hp) (label_mem.1 hp).2

theorem classification (s : ℕ) :
    winners 6 (width s)={b | ∃ f x, (f,x) ∈ labels s ∧ grid s (f,x)=b} := by
  ext b
  constructor
  · intro h
    obtain ⟨⟨f,x⟩,hp,eq⟩ := represented h
    exact ⟨f,x,hp,eq⟩
  · rintro ⟨f,x,hp,rfl⟩
    exact winner hp

def values (s : ℕ) := (labels s).map (weight s)
def expected (s : ℕ) := if s=0 then 22 else if s=1 then 28 else 36
theorem finite_counts : ∀ k : Fin 3, (labels k).length=expected k ∧
    (∀ j : Fin 7, (values k).count (j:ℕ)=(histogram k)[(j:ℕ)]?.getD 0 ∧ (j:ℕ) ∈ values k) ∧
    (∀ j ∈ values k, j<7) ∧ (histogram k).length=7 := by decide +kernel

theorem select_table (s : ℕ) : ∃ k : Fin 3, labels s=labels k ∧ values s=values k ∧ histogram s=histogram k ∧ expected s=expected k := by
  match s with
  | 0 => exact ⟨0,rfl,rfl,rfl,rfl⟩
  | 1 => exact ⟨1,rfl,rfl,rfl,rfl⟩
  | _+2 => exact ⟨2,rfl,rfl,rfl,rfl⟩

theorem support (s j : ℕ) : j ∈ values s ↔ j<7 := by
  obtain ⟨k,_,eq,_,_⟩ := select_table s
  rw [eq]
  exact ⟨fun h => (finite_counts k).2.2.1 j h, fun h => ((finite_counts k).2.1 ⟨j,h⟩).2⟩

theorem coefficient (s j : ℕ) : (values s).count j=(histogram s)[j]?.getD 0 := by
  obtain ⟨k,_,eq,e,_⟩ := select_table s
  by_cases h : j<7
  · rw [eq,e]
    exact ((finite_counts k).2.1 ⟨j,h⟩).1
  · rw [List.count_eq_zero_of_not_mem (fun m => h ((support s j).1 m)),e,
        List.getElem?_eq_none (by rw [(finite_counts k).2.2.2]; omega)]
    rfl

theorem count_filtered (s : ℕ) (P : Picture 6 (width s) → Prop) (test : (ℕ × ℕ) → Bool)
    (agrees : ∀ p ∈ labels s, test p=true ↔ P (grid s p)) :
    Nat.card {b : Picture 6 (width s) // b ∈ winners 6 (width s) ∧ P b}=((labels s).filter test).length := by
  let indices := ((labels s).filter test).toFinset
  let image (p : indices) := grid s p.1
  have mem {p : (ℕ × ℕ)} : p ∈ indices ↔ p ∈ labels s ∧ test p=true := by simp [indices]
  have inj : Function.Injective image := fun x y h =>
    Subtype.ext (distinguishes (mem.1 x.2).1 (mem.1 y.2).1 h)
  let bucket : Set (Picture 6 (width s)) := {b | b ∈ winners 6 (width s) ∧ P b}
  have eq : bucket=Set.range image := by
    ext b
    constructor
    · rintro ⟨win,property⟩
      obtain ⟨p,hp,rfl⟩ := represented win
      exact ⟨⟨p,mem.2 ⟨hp,(agrees p hp).2 property⟩⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨hp,part⟩ := mem.1 p.2
      exact ⟨winner hp,(agrees _ hp).1 part⟩
  change Nat.card bucket=_
  rw [eq,← Nat.card_congr (Equiv.ofInjective image inj)]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup ((table s).1.filter test)


theorem total_grids (s : ℕ) : Nat.card (winners 6 (width s))=if s=0 then 22 else if s=1 then 28 else 36 := by
  have h : Nat.card (winners 6 (width s))=(labels s).length := by
    simpa using count_filtered s (fun _ => True) (fun _ => true) (by simp)
  obtain ⟨k,eq,_,_,target⟩ := select_table s
  change Nat.card _=expected s
  rw [h,eq,target]
  exact (finite_counts k).1

theorem black_multiplicity (s j : ℕ) :
    Nat.card {b : Picture 6 (width s) // b ∈ winners 6 (width s) ∧ blackSquares b=6*s+2*j}=
      (histogram s)[j]?.getD 0 := by
  rw [←coefficient,values,List.count_eq_length_filter,List.filter_map,List.length_map]
  apply count_filtered
  intro p hp
  change (weight s p==j)=true ↔ _
  rw [beq_iff_eq,ink hp]
  omega

theorem black_spectrum (s n : ℕ) :
    (∃ b ∈ winners 6 (width s), blackSquares b=n) ↔ ∃ j ≤ 6, n=6*s+2*j := by
  constructor
  · rintro ⟨b,h,cnt⟩
    obtain ⟨p,hp,rfl⟩ := represented h
    have mem : weight s p ∈ values s := List.mem_map.2 ⟨p,hp,rfl⟩
    exact ⟨weight s p,by have := (support s _).1 mem; omega,cnt.symm.trans (ink hp)⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨p,hp,eq⟩ := List.mem_map.1 ((support s j).2 (by omega))
    exact ⟨_,winner hp,(ink hp).trans (by rw [eq])⟩

end OddWidthCrosswords
