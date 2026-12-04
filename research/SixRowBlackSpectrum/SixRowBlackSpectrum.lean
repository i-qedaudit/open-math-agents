import SixWordPictures
import SixBlackUpper

/-! Exact numbers of labeled clue-optimal six-row grids, refined by their black-square counts. -/
namespace SixRowBlackSpectrum
open CrosswordRigidity BlackBands SixWordLayout SixWordPictures SixWordSearch SixWordWeights
open SixTransferSeeds SixStripTransfer

def histogram : ℕ → List ℕ
  | 0 => [1,2,5,10,10,8,6,4,2]
  | 1 => [2,4,10,16,18,18,14,8,4]
  | 2 => [2,8,20,32,38,34,24,10,4]
  | _+3 => finalHistogram

theorem expanded (s : ℕ) : weights s=expand (histogram s) := by
  match s with
  | 0 => exact zero_read
  | 1 => exact one_read
  | 2 => exact width_two
  | _+3 => exact eventual (by omega)

theorem finite_tables : ∀ k : Fin 4,
    (∀ j : Fin 9, (expand (histogram k)).count (j:ℕ)=(histogram k)[(j:ℕ)]?.getD 0 ∧
      (j:ℕ) ∈ expand (histogram k)) ∧
    (∀ j ∈ expand (histogram k), j<9) ∧ (histogram k).length=9 := by decide +kernel

theorem lookup (s : ℕ) : ∃ k : Fin 4, histogram s=histogram k := by
  match s with
  | 0 => exact ⟨0,rfl⟩
  | 1 => exact ⟨1,rfl⟩
  | 2 => exact ⟨2,rfl⟩
  | _+3 => exact ⟨3,rfl⟩

theorem support (s j : ℕ) : j ∈ weights s ↔ j<9 := by
  obtain ⟨k,e⟩ := lookup s
  rw [expanded,e]
  exact ⟨fun h => (finite_tables k).2.1 _ h,fun h => ((finite_tables k).1 ⟨j,h⟩).2⟩

theorem coefficient (s j : ℕ) : (weights s).count j=(histogram s)[j]?.getD 0 := by
  obtain ⟨k,e⟩ := lookup s
  by_cases h : j<9
  · rw [expanded,e]
    exact ((finite_tables k).1 ⟨j,h⟩).1
  · rw [List.count_eq_zero_of_not_mem (fun m => h ((support s j).1 m)),e,
        List.getElem?_eq_none (by rw [(finite_tables k).2.2]; omega)]
    rfl

theorem count_filtered (s : ℕ) (P : Picture 6 (dim s) → Prop) (test : Code → Bool)
    (agrees : ∀ p ∈ codes s, test p=true ↔ P (grid s p)) :
    Nat.card {b : Picture 6 (dim s) // b ∈ winners 6 (dim s) ∧ P b}=((codes s).filter test).length := by
  let indices := ((codes s).filter test).toFinset
  let image (p : indices) := grid s p.1
  have mem {p : Code} : p ∈ indices ↔ p ∈ codes s ∧ test p=true := by simp [indices]
  have inj : Function.Injective image := fun x y h =>
    Subtype.ext (distinguishes (mem.1 x.2).1 (mem.1 y.2).1 h)
  let bucket : Set (Picture 6 (dim s)) := {b | b ∈ winners 6 (dim s) ∧ P b}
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
  exact List.toFinset_card_of_nodup ((codes_nodup s).filter test)

theorem cardinality (s : ℕ) : Nat.card (winners 6 (dim s))=(weights s).length := by
  have h := count_filtered s (fun _ => True) (fun _ => true) (by simp)
  have len := (distribution s).length_eq
  simpa using (show Nat.card (winners 6 (dim s))=(codes s).length from by simpa using h).trans
    (by simpa using len)

theorem total_grids (s : ℕ) :
    Nat.card (winners 6 (dim s))=if s=0 then 48 else if s=1 then 94 else if s=2 then 172 else 180 := by
  rw [cardinality]
  match s with
  | 0 => exact six_total
  | 1 => exact ten_total
  | 2 => exact fourteen_total
  | _+3 => simpa using long_total (s:=_+3) (by omega)

theorem black_multiplicity (s j : ℕ) :
    Nat.card {b : Picture 6 (dim s) // b ∈ winners 6 (dim s) ∧ blackSquares b=6*s+2*j}=
      (histogram s)[j]?.getD 0 := by
  rw [←coefficient,←(distribution s).count_eq j,List.count_eq_length_filter,List.filter_map,List.length_map]
  apply count_filtered
  intro p hp
  change (score p==j)=true ↔ _
  rw [beq_iff_eq,black_count hp]
  omega

theorem black_spectrum (s n : ℕ) :
    (∃ b ∈ winners 6 (dim s), blackSquares b=n) ↔ ∃ j ≤ 8, n=6*s+2*j := by
  constructor
  · rintro ⟨b,win,cnt⟩
    obtain ⟨p,hp,rfl⟩ := represented win
    have mem := (distribution s).mem_iff.1 (List.mem_map.2 ⟨p,hp,rfl⟩)
    exact ⟨score p,by have := (support s _).1 mem; omega,cnt.symm.trans (black_count hp)⟩
  · rintro ⟨j,hj,rfl⟩
    have mem := (distribution s).mem_iff.2 ((support s j).2 (by omega))
    obtain ⟨p,hp,eq⟩ := List.mem_map.1 mem
    exact ⟨_,winner hp,(black_count hp).trans (by rw [eq])⟩

end SixRowBlackSpectrum
