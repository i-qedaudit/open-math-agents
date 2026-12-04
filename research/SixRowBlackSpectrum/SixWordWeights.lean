import SixWordSearch

/-! The transfer counts one exponent per word, preserving repetitions at equal black counts. -/
namespace SixWordWeights
open SixStripData SixBandWords SixWordSearch SixStripReversal SixStripTransfer SixTransferSeeds

def energy (v : List ℕ) := (v.map excess).sum
def halfEnergy (v : List ℕ) := energy v/2
def score (p : ℕ × List ℕ) := borderDark p.1+halfEnergy p.2

theorem energy_wrap {x : ℕ} (hx : x ∈ bands) (v : List ℕ) :
    energy (wrap x v)=energy v+2*excess x := by
  simp [energy,wrap,(band_reflection _ hx).2.2.1]
  omega

theorem half_wrap {x : ℕ} (hx : x ∈ bands) (v : List ℕ) :
    halfEnergy (wrap x v)=halfEnergy v+excess x := by
  unfold halfEnergy
  rw [energy_wrap hx]
  omega

theorem tails_even {odd : Bool} (n x : ℕ) {v : List ℕ} (h : v ∈ tails odd n x) : energy v%2=0 := by
  induction n generalizing x v with
  | zero =>
    cases odd
    · simp only [tails,Bool.false_eq_true,ite_false] at h
      split at h <;> try simp only [List.not_mem_nil] at h
      obtain rfl := List.mem_singleton.1 h
      rfl
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 h
      simpa [energy] using center_even y (List.mem_filter.1 hy).1
  | succ n ih =>
    obtain ⟨y,hy,_,u,hu,rfl⟩ := branch_mem.1 h
    rw [energy_wrap hy]
    have := ih _ hu
    omega

theorem words_even {s f : ℕ} {v : List ℕ} (h : v ∈ words s f) : energy v%2=0 := by
  match s with
  | 0 =>
    change v ∈ (if zeroOK f then [[]] else []) at h
    split at h <;> try simp only [List.not_mem_nil] at h
    obtain rfl := List.mem_singleton.1 h
    rfl
  | 1 =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 h
    simpa [energy] using center_even y (List.mem_filter.1 hy).1
  | _+2 =>
    obtain ⟨y,hy,_,u,hu,rfl⟩ := branch_mem.1 h
    rw [energy_wrap hy]
    have := tails_even _ _ hu
    omega

theorem insert_perm (t : ℕ) (xs : List ℕ) : (insertExponent t xs).Perm (t::xs) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [insertExponent]
    split
    · rfl
    · exact (ih.cons u).trans (.swap ..)

theorem normalize_perm (xs : List ℕ) : (normalize xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih => exact (insert_perm t (normalize xs)).trans (ih.cons t)

theorem tails_weights (odd : Bool) (n x : ℕ) :
    ((tails odd n x).map halfEnergy).Perm (iteration odd n x) := by
  induction n generalizing x with
  | zero =>
    cases odd
    · simp only [tails,iteration,terminal,Bool.false_eq_true,ite_false]
      split <;> rfl
    · simp only [tails,iteration,terminal,ite_true,List.map_map]
      exact (normalize_perm _).symm
  | succ n ih =>
    unfold iteration advance
    apply List.Perm.trans _ (normalize_perm _).symm
    rw [tails,branch,List.map_flatMap]
    apply List.Perm.flatMap_left
    intro y hy
    by_cases edge : ordered x y=true
    · simp only [edge,ite_true,List.map_map]
      have maps : halfEnergy ∘ wrap y=(fun t => t+excess y) ∘ halfEnergy := funext (half_wrap hy)
      rw [maps,← List.map_map]
      exact (ih y).map _
    · simp [edge]

theorem optional_map {α : Type} (ls : List ℕ) (test : ℕ → Bool) (f : ℕ → α) :
    (ls.flatMap (fun x => if test x then [f x] else []))=(ls.filter test).map f := by
  induction ls with
  | nil => rfl
  | cons a t ih =>
    by_cases h : test a=true <;> simp [h,ih]

theorem distribution (s : ℕ) : ((codes s).map score).Perm (weights s) := by
  rw [codes,List.map_flatMap]
  match s with
  | 0 =>
    apply List.Perm.trans _ (normalize_perm _).symm
    rw [← optional_map]
    apply List.Perm.flatMap_left
    intro f _
    change (((if zeroOK f then ([[]] : List (List ℕ)) else []).map (fun v => (f,v))).map score).Perm _
    by_cases ok : zeroOK f=true <;> simp [ok,score,halfEnergy,energy]
  | 1 =>
    apply List.Perm.trans _ (normalize_perm _).symm
    apply List.Perm.flatMap_left
    intro f _
    simp only [words,List.map_map]
    rfl
  | m+2 =>
    apply List.Perm.trans _ (normalize_perm _).symm
    apply List.Perm.flatMap_left
    intro f _
    simp only [words,branch,List.map_flatMap]
    apply List.Perm.flatMap_left
    intro x hx
    by_cases edge : starts f x=true
    · simp only [edge,ite_true,List.map_map]
      let bump := fun t => t+borderDark f+excess x
      have eq : (score ∘ (fun v => (f,v)) ∘ wrap x)=bump ∘ halfEnergy := by
        funext v
        change borderDark f+halfEnergy (wrap x v)=halfEnergy v+borderDark f+excess x
        rw [half_wrap hx]
        omega
      change (List.map (score ∘ (fun v => (f,v)) ∘ wrap x) _).Perm _
      rw [eq,← List.map_map]
      exact (tails_weights _ _ x).map bump
    · simp [edge]

end SixWordWeights
