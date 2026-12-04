import RigidityProfile

/-! An ordered run profile gives exactly the indicated white starts and minimum length three. -/
namespace RigidityRuns
open Finset RigidityProfile BlackBands RectLines
open WeakLines (Line count starts mem_starts)

theorem realize {s : ℕ} {p : Profile s} {w : Line} (readP : Reads p w) :
    Minimum 3 (dim s) w ∧ count (dim s) w=s+1 := by
  let L (i : ℕ) := 4*i+p.first i
  let U (i : ℕ) := 4*i+3+p.last i
  have len (i : ℕ) (hi : i ≤ s) : L i+3 ≤ U i := by
    have := (p.room i hi).1
    dsimp [L,U]; omega
  have fits (i : ℕ) (hi : i ≤ s) : U i ≤ dim s := by
    have := (p.room i hi).2
    dsimp [U,dim]; omega
  have order {i j : ℕ} (lt : i<j) (js : j ≤ s) : U i<L j := by
    have b := (p.room i (by omega)).2
    by_cases adj : j=i+1
    · subst j
      have := p.gap i (by omega)
      dsimp [U,L]; omega
    · dsimp [U,L]; omega
  have white {i j : ℕ} (hi : i ≤ s) (a : L i ≤ j) (b : j<U i) : w j=true :=
    (readP _ (by have := fits i hi; omega)).mpr ⟨i,hi,a,b⟩
  have start_iff (j : ℕ) : j ∈ starts (dim s) w ↔ ∃ i ≤ s, L i=j := by
    constructor
    · intro h
      obtain ⟨hj,yes,prev⟩ := mem_starts.mp h
      obtain ⟨i,hi,lo,up⟩ := (readP _ hj).mp yes
      change L i ≤ j at lo
      change j<U i at up
      refine ⟨i,hi,?_⟩
      rcases prev with rfl|dark
      · omega
      · by_contra ne
        have := white hi (j:=j-1) (by omega) (by omega)
        simp [dark] at this
    · rintro ⟨i,hi,rfl⟩
      have long := len i hi
      have last := fits i hi
      refine mem_starts.mpr ⟨by omega,white hi le_rfl (by omega),?_⟩
      by_cases zero : L i=0
      · exact Or.inl zero
      · right
        cases col : w (L i-1) with
        | false => rfl
        | true =>
          obtain ⟨k,hk,lo,up⟩ := (readP _ (by omega)).mp col
          change L k ≤ L i-1 at lo
          change L i-1<U k at up
          rcases lt_trichotomy k i with lt|rfl|gt
          · have := order lt hi; omega
          · omega
          · have := order gt hk; omega
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := (start_iff j).mp hj
    have length := len i hi
    refine ⟨length.trans (fits i hi),fun k lo up => white hi lo (by omega)⟩
  · have eq : starts (dim s) w=(range (s+1)).image L := by
      ext j
      simp only [start_iff,mem_image,mem_range,Nat.lt_succ_iff]
    have inj : Set.InjOn L (range (s+1)) := by
      intro i hi j hj same
      have a : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
      have b : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
      rcases lt_trichotomy i j with lt|e|gt
      · have := order lt b; have := len i a; omega
      · exact e
      · have := order gt a; have := len j b; omega
    rw [count,eq,card_image_of_injOn inj,card_range]

end RigidityRuns
