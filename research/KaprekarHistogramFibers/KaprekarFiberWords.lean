import KaprekarRawGaps

/-! An explicit bijection between unreflected gap codes and actual one-step output words. -/
namespace KaprekarFiberWords
open KaprekarRawGaps KaprekarImageCodes KaprekarImageGaps KaprekarImageWords
open KaprekarDigits KaprekarWidth KaprekarHistograms KaprekarIntervalWords

def render (b z : ℕ) : List ℕ → List ℤ
  | [] => List.replicate z 0
  | a::t => let rv := (a::t).reverse
            output b a (rv.headD 0) (t.map Nat.cast) (rv.tail.map Nat.cast) z

def display (b w : ℕ) (c : Code) := render b (w-2*(gaps c).length) (gaps c)
def outputs (b w : ℕ) : Set (List ℤ) :=
  {y | ∃ v : List ℤ, valid b v ∧ v.length=w ∧ fixed b v=y}

private theorem from_peel {b : ℕ} (hb : 2≤b) {v s : List ℤ} (vv : valid b v) (perm : v.Perm s)
    (ord : s.Pairwise (·≤·)) {p : List ℕ} {z : ℕ} (peel : Peel s (p.map Nat.cast) z) :
    fixed b v=render b z p := by
  have vs : valid b s := fun k hk => vv k (perm.mem_iff.mpr hk)
  cases p with
  | nil =>
    cases peel with
    | flat a n =>
      exact (same_fixed vv vs ((perm_iff vv vs).mp perm)).trans (flat_fixed (by exact_mod_cast hb) _ _)
  | cons a t =>
    cases h : (a::t).reverse with
    | nil => simp at h
    | cons d u =>
      have rev : ((a:ℤ)::t.map Nat.cast).reverse=(d:ℤ)::u.map Nat.cast := by
        simpa only [List.map_cons,List.map_reverse] using congrArg (List.map (Nat.cast : ℕ → ℤ)) h
      simpa only [render,h,List.headD_cons,List.tail_cons] using
        fixed_of_peel (by exact_mod_cast hb) vv perm ord peel rev

private def baseDigit {b : ℕ} (hb : 2≤b) : Fin b := ⟨0,by omega⟩
private def edge {b : ℕ} (hb : 2≤b) (p : ℕ) : Edge b := (baseDigit hb,⟨p%b,Nat.mod_lt _ (by omega)⟩)

theorem gap_range {b : ℕ} (hb : 2≤b) (w : ℕ) (y : List ℤ) :
    y∈outputs b w ↔ ∃ g, allowed b w g ∧ render b (w-2*g.length) g=y := by
  constructor
  · rintro ⟨v,vv,sz,rfl⟩
    let s := sorted v
    have perm : s.Perm v := List.perm_insertionSort _ _
    have ord : s.Pairwise (·≤·) := List.pairwise_insertionSort _ _
    have vs : valid b s := fun k hk => vv k (perm.mem_iff.mp hk)
    obtain ⟨p,z,peel⟩ := peel_sorted s ord
    obtain ⟨m,es,ok,_,ep⟩ := extract hb peel ord vs
    let g := es.map gnat
    have within (e : Edge b) (he : e∈es) : 1≤gnat e ∧ gnat e<b ∧ (gnat e:ℤ)=gap e := by
      have h := (ok.2 e he).1
      unfold gnat gap digit at *; omega
    have ints : g.map Nat.cast=p := by
      rw [ep,List.map_map]
      exact List.map_congr_left (fun e he => (within e he).2.2)
    have ordered : g.Pairwise (·≥·) := by
      apply List.pairwise_map.mpr
      exact ok.1.imp fun {a d} h => by
        obtain ⟨hl,hr⟩ := h
        unfold gnat gap; omega
    have len := (congrArg List.length ints).symm
    have sizes := perm.length_eq.symm.trans peel.length_eq
    simp only [List.length_map] at len
    have cap : 2*g.length+z=w := by omega
    refine ⟨g,⟨ordered,?_,by omega⟩,?_⟩
    · intro k hk; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
      exact ⟨(within e he).1,(within e he).2.1⟩
    · rw [show w-2*g.length=z by omega]
      exact (from_peel hb vv perm.symm ord (ints.symm ▸ peel)).symm
  · rintro ⟨g,⟨ord,bounds,cap⟩,rfl⟩
    let z := w-2*g.length
    let m := baseDigit hb
    let es := g.map (edge hb)
    have ok : good m es := by
      constructor
      · apply List.pairwise_map.mpr
        exact ord.imp_of_mem fun {x y} hx hy h => by
          simpa [encloses,edge,digit,Nat.mod_eq_of_lt (bounds x hx).2,Nat.mod_eq_of_lt (bounds y hy).2] using h
      · intro e he
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
        have h := bounds i hi
        simp [around,m,edge,baseDigit,digit,Nat.mod_eq_of_lt h.2,show 0 < i by omega]
    obtain ⟨order,peel⟩ := build z ok
    have eq : es.map gap=g.map Nat.cast := by
      rw [List.map_map]
      exact List.map_congr_left (fun x hx => by simp [edge,baseDigit,gap,digit,Nat.mod_eq_of_lt (bounds x hx).2])
    refine ⟨word m z es,valid_word m z es,?_,from_peel hb (valid_word m z es) (.refl _) order (eq ▸ peel)⟩
    rw [length_word]; simp only [es,List.length_map,z]; omega

theorem code_range {b : ℕ} (hb : 2≤b) (w : ℕ) (y : List ℤ) :
    y∈outputs b w ↔ ∃ c, rawOk b w c ∧ display b w c=y := by
  rw [gap_range hb]
  constructor
  · rintro ⟨g,hg,eq⟩; obtain ⟨c,h,rfl⟩ := of_allowed hg
    exact ⟨c,h,eq⟩
  · rintro ⟨c,h,eq⟩; exact ⟨gaps c,allowed_gaps h,eq⟩

end KaprekarFiberWords
