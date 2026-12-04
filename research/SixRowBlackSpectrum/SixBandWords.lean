import SixStripReversal

/-! Removing the outside pair of reflected bands preserves exactly the interior path conditions. -/
namespace SixBandWords
open SixStripData SixStripReversal

abbrev Edge (x y : ℕ) := ordered x y=true
def letters (v : List ℕ) := ∀ y ∈ v, y ∈ bands
def mirror (v : List ℕ) := v.reverse.map reflect
def wrap (x : ℕ) (v : List ℕ) := x::(v++[reflect x])
def middle (x : ℕ) (v : List ℕ) := letters v ∧ mirror v=v ∧ (wrap x v).IsChain Edge

theorem wrap_injective (x : ℕ) : Function.Injective (wrap x) := by
  intro a b h
  exact List.append_cancel_right (List.cons.inj h).2

theorem mirror_ends (y z : ℕ) (v : List ℕ) :
    mirror (y::(v++[z]))=reflect z::(mirror v++[reflect y]) := by
  simp [mirror]

theorem split_word {v : List ℕ} (h : 2 ≤ v.length) :
    ∃ y u z, v=y::(u++[z]) := by
  cases v with
  | nil => simp at h
  | cons y tail =>
    have nz : tail ≠ [] := by rintro rfl; simp at h
    exact ⟨y,tail.dropLast,tail.getLast nz,congrArg (List.cons y) (List.dropLast_append_getLast nz).symm⟩

theorem ends_match {y z : ℕ} {v : List ℕ}
    (h : mirror (y::(v++[z]))=y::(v++[z])) : z=reflect y := by
  rw [mirror_ends] at h
  have ends := List.append_inj_right' (List.cons.inj h).2 (by simp)
  exact (List.cons.inj ends).1.symm

theorem letters_wrap (y : ℕ) (v : List ℕ) : letters (wrap y v) ↔ y ∈ bands ∧ letters v := by
  constructor
  · intro h
    exact ⟨h _ (.head _),fun z hz => h z (.tail _ (List.mem_append_left _ hz))⟩
  · rintro ⟨hy,hv⟩ z hz
    simp [wrap] at hz
    rcases hz with rfl|hz|rfl
    · exact hy
    · exact hv _ hz
    · exact (band_reflection _ hy).1

theorem mirror_wrap {y : ℕ} (hy : y ∈ bands) (v : List ℕ) :
    mirror (wrap y v)=wrap y v ↔ mirror v=v := by
  simp only [wrap,mirror_ends,(band_reflection y hy).2.1,List.cons.injEq,true_and,List.append_cancel_right_eq]

theorem outer_chain (x y : ℕ) (v : List ℕ) :
    (wrap x (wrap y v)).IsChain Edge ↔ Edge x y ∧ (wrap y v).IsChain Edge := by
  simp only [wrap,List.cons_append,List.append_assoc,List.nil_append,List.isChain_cons_cons,
    List.isChain_cons_append_cons_cons,List.IsChain.singleton,and_true]
  constructor
  · rintro ⟨h,k,_⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨h,k,opposite_order h⟩

theorem middle_wrap (x y : ℕ) (v : List ℕ) :
    middle x (wrap y v) ↔ y ∈ bands ∧ Edge x y ∧ middle y v := by
  unfold middle
  rw [letters_wrap,outer_chain]
  constructor
  · rintro ⟨⟨hy,lettersV⟩,mir,h,chain⟩
    exact ⟨hy,h,lettersV,(mirror_wrap hy _).1 mir,chain⟩
  · rintro ⟨hy,h,lettersV,mir,chain⟩
    exact ⟨⟨hy,lettersV⟩,(mirror_wrap hy _).2 mir,h,chain⟩

theorem middle_nil (x : ℕ) : middle x [] ↔ Edge x (reflect x) := by
  simp [middle,letters,mirror,wrap]

theorem middle_one (x y : ℕ) : middle x [y] ↔ y ∈ centers ∧ Edge x y := by
  simp only [middle,letters,List.mem_singleton,forall_eq,mirror,List.reverse_singleton,List.map_singleton,
    List.cons.injEq,and_true,wrap,List.singleton_append,List.isChain_cons_cons,List.IsChain.singleton,
    center_mem]
  constructor
  · rintro ⟨hy,turn,h,_⟩
    exact ⟨⟨hy,turn⟩,h⟩
  · rintro ⟨⟨hy,turn⟩,h⟩
    exact ⟨hy,turn,h,turn ▸ opposite_order h⟩

end SixBandWords
